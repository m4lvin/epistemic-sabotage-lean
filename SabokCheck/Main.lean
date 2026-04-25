import EpistemicSabotage.HistoryBased

/-! # SabokCheck — Model Checker for Epistemic Sabotage Modal Logic

This executable reads a file describing a graph model, a starting node,
a history of moves/deletions, and one or more queries (formulas).
It then checks each formula using the `Decidable` instances from the library.
-/

/-- Trim whitespace from a string, returning a `String`. -/
private def strim (s : String) : String := s.trimAscii.toString

/-! ## Formula Parser -/

open Form in
/-- Parse a formula string into a `Form String`.

Syntax (recursive‐descent, right‐to‐left for unary prefix operators):
- `T`          → `Form.top`
- `F`          → `⊥` (= `~ ⊤`)
- `~ φ`        → `Form.neg φ`
- `K φ`        → `Form.K φ`
- `<> φ`       → `Form.mov φ`
- `[] φ`       → `Form.movBox φ`
- `<D> φ`      → `Form.del φ`
- `[D] φ`      → `Form.delBox φ`
- `( φ & ψ )`  → `Form.conj φ ψ`
- `( φ | ψ )`  → disjunction (encoded via neg/conj)
- `( φ -> ψ )` → implication (encoded via neg/conj)
- alphanumeric token → `Form.atom token`

Atoms are single‐character tokens (letters or digits) that are not reserved.
Reserved tokens: `T` (top), `F` (bottom), `K` (knowledge), `D` (used in `<D>`, `[D]`).
-/
partial def parseForm (s : String) : Option (@Form String) := do
  let (f, rest) ← parseExpr (strim s).toList
  if rest.all Char.isWhitespace then some f else none
where
  skipWS : List Char → List Char
    | c :: cs => if c.isWhitespace then skipWS cs else c :: cs
    | [] => []
  parseExpr (cs : List Char) : Option (@Form String × List Char) := do
    let cs := skipWS cs
    match cs with
    | [] => none
    | 'T' :: rest => some (.top, rest)
    | 'F' :: rest => some (.neg .top, rest)
    | '~' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.neg φ, rest')
    | 'K' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.K φ, rest')
    | '<' :: 'D' :: '>' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.del φ, rest')
    | '<' :: '>' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.mov φ, rest')
    | '[' :: 'D' :: ']' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.delBox φ, rest')
    | '[' :: ']' :: rest => do
        let (φ, rest') ← parseExpr rest
        return (.movBox φ, rest')
    | '(' :: rest => do
        let (φ, rest') ← parseExpr rest
        let rest' := skipWS rest'
        match rest' with
        | '&' :: rest'' => do
            let (ψ, rest''') ← parseExpr rest''
            let rest''' := skipWS rest'''
            match rest''' with
            | ')' :: rest'''' => return (.conj φ ψ, rest'''')
            | _ => none
        | '|' :: rest'' => do
            let (ψ, rest''') ← parseExpr rest''
            let rest''' := skipWS rest'''
            match rest''' with
            | ')' :: rest'''' => return (.neg (.conj (.neg φ) (.neg ψ)), rest'''')
            | _ => none
        | '-' :: '>' :: rest'' => do
            let (ψ, rest''') ← parseExpr rest''
            let rest''' := skipWS rest'''
            match rest''' with
            | ')' :: rest'''' => return (.imp φ ψ, rest'''')
            | _ => none
        | ')' :: rest'' => return (φ, rest'')
        | _ => none
    -- atom: a single alphanumeric character that is not reserved (K, T, F, D)
    | c :: rest =>
        if (c.isAlpha || c.isDigit) && c != 'K' && c != 'T' && c != 'F' && c != 'D' then
          some (.atom (String.singleton c), rest)
        else
          none

/-! ## Input File Parser -/

/-- A parsed input file. -/
structure InputFile where
  nodes : List (Nat × List String)
  links : List (Nat × Nat)
  start : Nat
  history : List (String × Nat × Nat)
  queries : List String

/-- Trim and split a string by newlines, dropping empty lines. -/
def splitLines (s : String) : List String :=
  (s.splitOn "\n").map strim |>.filter (· ≠ "")

/-- Parse a node line like "1:p,q" or "3:" or "4" -/
def parseNodeLine (line : String) : Option (Nat × List String) := do
  let parts := line.splitOn ":"
  match parts with
  | [numStr] => do
      let n ← (strim numStr).toNat?
      return (n, [])
  | [numStr, atomStr] => do
      let n ← (strim numStr).toNat?
      let atomStr' := strim atomStr
      let atoms := if atomStr'.isEmpty then []
                   else (atomStr'.splitOn ",").map strim |>.filter (· ≠ "")
      return (n, atoms)
  | _ => none

/-- Parse a link line like "1->2" -/
def parseLinkLine (line : String) : Option (Nat × Nat) := do
  let parts := line.splitOn "->"
  match parts with
  | [aStr, bStr] => do
      let a ← (strim aStr).toNat?
      let b ← (strim bStr).toNat?
      return (a, b)
  | _ => none

/-- Parse a history line like "move 1 2" or "del 3 4" -/
def parseHistLine (line : String) : Option (String × Nat × Nat) := do
  let parts := line.splitOn " " |>.filter (· ≠ "")
  match parts with
  | [kind, aStr, bStr] => do
      let a ← (strim aStr).toNat?
      let b ← (strim bStr).toNat?
      return (strim kind, a, b)
  | _ => none

/-- Parse the full input file. -/
def parseInputFile (contents : String) : Option InputFile := do
  let contents := contents.replace "\r\n" "\n"
  let lines := splitLines contents
  let mut section_ := ""
  let mut nodes : List (Nat × List String) := []
  let mut links : List (Nat × Nat) := []
  let mut start_ : Option Nat := none
  let mut history : List (String × Nat × Nat) := []
  let mut queries : List String := []
  for line in lines do
    if line == "NODES" then
      section_ := "NODES"
    else if line == "LINKS" then
      section_ := "LINKS"
    else if line == "START" then
      section_ := "START"
    else if line == "HISTORY" then
      section_ := "HISTORY"
    else if line == "QUERY" then
      section_ := "QUERY"
    else
      match section_ with
      | "NODES" =>
          match parseNodeLine line with
          | some n => nodes := nodes ++ [n]
          | none => return ← none
      | "LINKS" =>
          match parseLinkLine line with
          | some l => links := links ++ [l]
          | none => return ← none
      | "START" =>
          match (strim line).toNat? with
          | some n => start_ := some n
          | none => return ← none
      | "HISTORY" =>
          match parseHistLine line with
          | some h => history := history ++ [h]
          | none => return ← none
      | "QUERY" =>
          queries := queries ++ [line]
          section_ := ""
      | _ => return ← none
  let s ← start_
  return { nodes, links, start := s, history, queries }

/-! ## Building the model and evaluating -/

/-- Build a `PreModel` with `Fin n` as node type and `String` as atom type.
Each node `i` automatically satisfies atom `toString i`,
plus any atoms explicitly listed in the input. -/
def mkPreModel (n : Nat)
    (nodeAtoms : List (Nat × List String)) : @PreModel String where
  N := Fin n
  N_decEq := instDecidableEqFin n
  N_fin := Fin.fintype n
  -- V takes (atomName : String) then (node : Fin n) → Bool
  V := fun atomName ⟨i, _⟩ =>
    -- Node i satisfies atom "i" automatically (node identity)
    toString i == atomName ||
    -- … or if it was explicitly listed
    nodeAtoms.any fun (j, atoms) => i == j && atoms.contains atomName

/-- Build the initial relation from a list of edges. -/
def mkRelation (n : Nat) (links : List (Nat × Nat)) : @Relation (Fin n) :=
  links.foldl (fun acc (a, b) =>
    if ha : a < n then
      if hb : b < n then
        acc ∪ {(⟨a, ha⟩, ⟨b, hb⟩)}
      else acc
    else acc) ∅

/-- Convert a history line to an `Action`. -/
def mkAction (n : Nat) (kind : String) (a b : Nat) : Option (@Action (Fin n)) :=
  if ha : a < n then
    if hb : b < n then
      match kind with
      | "move" => some (.move ⟨a, ha⟩ ⟨b, hb⟩)
      | "del" => some (.del ⟨a, ha⟩ ⟨b, hb⟩)
      | _ => none
    else none
  else none

/-- Execute a list of actions in order on a state, returning the final HState.
Actions are executed left-to-right; each new action is prepended to the history. -/
def buildHState {M : @PreModel String} (S₀ : @State String M)
    (actions : List (@Action M.N)) : Option (@HState String M) :=
  go S₀ [] (by simp [History.isExecutable]) actions
where
  go (S₀ : @State String M) (σ : @History M.N) (hExec : History.isExecutable S₀ σ)
      (remaining : List (@Action M.N)) : Option (@HState String M) :=
    match remaining with
    | [] => some ⟨S₀, σ, hExec⟩
    | a :: rest =>
        let σ' : @History M.N := a :: σ
        if h : History.isExecutable S₀ σ' then
          go S₀ σ' h rest
        else
          none

/-- Run the model checker on a parsed input file.
Returns a list of `(query_string, result_bool)` pairs. -/
def runCheck (input : InputFile) : Except String (List (String × Bool)) := do
  let nodeIds := input.nodes.map Prod.fst
  if nodeIds.isEmpty then
    throw "No nodes defined"
  let n := nodeIds.foldl Nat.max 0 + 1
  let M := mkPreModel n input.nodes
  let rel := mkRelation n input.links
  if hs : input.start < n then
    let S₀ : @State String M := ⟨rel, ⟨input.start, hs⟩⟩
    let mut actions : List (@Action M.N) := []
    for (kind, a, b) in input.history do
      match mkAction n kind a b with
      | some act => actions := actions ++ [act]
      | none => throw s!"Invalid history action: {kind} {a} {b}"
    match buildHState S₀ actions with
    | none => throw "History is not executable from the given start state"
    | some hstate =>
        let mut results : List (String × Bool) := []
        for q in input.queries do
          match parseForm q with
          | none => throw s!"Failed to parse formula: {q}"
          | some φ =>
              let result := @decide (HState.eval hstate φ) (HState.eval_dec φ)
              results := results ++ [(q, result)]
        return results
  else
    throw s!"Start node {input.start} is out of range (max node id is {n - 1})"

def main (args : List String) : IO UInt32 := do
  match args with
  | [filename] =>
    let contents ← IO.FS.readFile filename
    match parseInputFile contents with
    | none =>
        IO.eprintln "Error: Failed to parse input file."
        return 1
    | some input =>
        match runCheck input with
        | .error msg =>
            IO.eprintln s!"Error: {msg}"
            return 1
        | .ok results =>
            for (_, result) in results do
              IO.println (if result then "TRUE" else "FALSE")
            return 0
  | _ =>
      IO.eprintln "Usage: sabokcheck <input-file>"
      return 1
