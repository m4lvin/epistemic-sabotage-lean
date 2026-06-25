import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

/-! # SabokCheck — Model Checker for Epistemic Sabotage Modal Logic

This executable reads a file describing a graph model, a starting node,
a history of moves/deletions, and one or more queries (formulas).
It then checks each formula using the `Decidable` instances from the library.

Usage:
  sabokcheck --history <input-file>
  sabokcheck --graph   <input-file>
-/

/-! ## Formula Parser -/

open Form in
/-- Parse a formula string into a `Form String`.

Syntax (recursive-descent, right-too-left for unary prefix operators):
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

Atoms are single-character tokens (letters or digits) that are not reserved.
Reserved tokens: `T` (top), `F` (bottom), `K` (knowledge), `D` (used in `<D>`, `[D]`).
-/
partial def parseForm (s : String) : Option (@Form String) := do
  let (f, rest) ← go s.trimAscii.toString.toList
  if rest.all Char.isWhitespace then some f else none
where
  go (cs : List Char) : Option (@Form String × List Char) := do
    let cs := cs.dropWhile Char.isWhitespace
    match cs with
    | [] => none
    | 'T' :: rest => some (.top, rest)
    | 'F' :: rest => some (.neg .top, rest)
    | '~' :: rest => let (φ, r) ← go rest; return (.neg φ, r)
    | 'K' :: rest => let (φ, r) ← go rest; return (.K φ, r)
    | '<' :: 'D' :: '>' :: rest => let (φ, r) ← go rest; return (.del φ, r)
    | '<' :: '>' :: rest        => let (φ, r) ← go rest; return (.mov φ, r)
    | '[' :: 'D' :: ']' :: rest => let (φ, r) ← go rest; return (.delBox φ, r)
    | '[' :: ']' :: rest        => let (φ, r) ← go rest; return (.movBox φ, r)
    | '(' :: rest => do
        let (φ, rest) ← go rest
        let rest := rest.dropWhile Char.isWhitespace
        match rest with
        | '&' :: rest =>
            let (ψ, rest) ← go rest
            let rest := rest.dropWhile Char.isWhitespace
            match rest with | ')' :: rest => return (.conj φ ψ, rest) | _ => none
        | '|' :: rest =>
            let (ψ, rest) ← go rest
            let rest := rest.dropWhile Char.isWhitespace
            match rest with
            | ')' :: rest => return (.neg (.conj (.neg φ) (.neg ψ)), rest) | _ => none
        | '-' :: '>' :: rest =>
            let (ψ, rest) ← go rest
            let rest := rest.dropWhile Char.isWhitespace
            match rest with | ')' :: rest => return (.imp φ ψ, rest) | _ => none
        | ')' :: rest => return (φ, rest)
        | _ => none
    | c :: rest =>
        if (c.isAlpha || c.isDigit) && c != 'K' && c != 'T' && c != 'F' && c != 'D' then
          some (.atom (String.singleton c), rest)
        else
          none

def f := "K<>[]F & <>K[]F"
#eval f.trimAscii.toString.toList.dropWhile Char.isWhitespace
/-! ## Input File Parser -/

/-- A parsed input file. -/
structure InputFile where
  nodes : List (Nat × List String)
  links : List (Nat × Nat)
  start : Nat
  history : List (String × Nat × Nat)
  queries : List String

private def trim (s : String) : String := s.trimAscii.toString

/-- Parse a node line like `1:p,q` or `3:` or `4`. -/
private def parseNodeLine (line : String) : Option (Nat × List String) := do
  match line.splitOn ":" with
  | [numStr] => return (← (trim numStr).toNat?, [])
  | [numStr, atomStr] =>
      let atoms := if (trim atomStr).isEmpty then []
                   else (atomStr.splitOn ",").map trim |>.filter (· ≠ "")
      return (← (trim numStr).toNat?, atoms)
  | _ => none

/-- Parse a link line like `1->2`. -/
private def parseLinkLine (line : String) : Option (Nat × Nat) := do
  match line.splitOn "->" with
  | [a, b] => return (← (trim a).toNat?, ← (trim b).toNat?)
  | _ => none

/-- Parse a history line like `move 1 2` or `del 3 4`. -/
private def parseHistLine (line : String) : Option (String × Nat × Nat) := do
  match (line.splitOn " ").filter (· ≠ "") with
  | [kind, a, b] => return (trim kind, ← (trim a).toNat?, ← (trim b).toNat?)
  | _ => none

/-- Parse the full input file. -/
def parseInputFile (contents : String) : Option InputFile := do
  let lines := ((contents.replace "\r\n" "\n").splitOn "\n").map trim |>.filter (· ≠ "")
  let mut section_ := ""
  let mut nodes : List (Nat × List String) := []
  let mut links : List (Nat × Nat) := []
  let mut start_ : Option Nat := none
  let mut history : List (String × Nat × Nat) := []
  let mut queries : List String := []
  for line in lines do
    if line ∈ ["NODES", "LINKS", "START", "HISTORY", "QUERY"] then
      section_ := line
    else
      match section_ with
      | "NODES"   => nodes   := nodes   ++ [← parseNodeLine line]
      | "LINKS"   => links   := links   ++ [← parseLinkLine line]
      | "START"   => start_  := some (← (trim line).toNat?)
      | "HISTORY" => history := history ++ [← parseHistLine line]
      | "QUERY"   => queries := queries ++ [line]; section_ := ""
      | _ => return ← none
  return { nodes, links, start := ← start_, history, queries }

/-! ## Building the model -/

/-- Build a `PreModel` from node descriptions. -/
def mkPreModel (n : Nat) (nodeAtoms : List (Nat × List String)) : @PreModel String where
  N := Fin n
  N_decEq := instDecidableEqFin n
  N_fin := Fin.fintype n
  V := fun ⟨i, _⟩ atomName =>
    toString i == atomName ||
    nodeAtoms.any fun (j, atoms) => i == j && atoms.contains atomName

/-- Build the initial relation from a list of edges. -/
def mkRelation (n : Nat) (links : List (Nat × Nat)) : Relation (Fin n) :=
  links.foldl (fun acc (a, b) =>
    if h : a < n ∧ b < n then acc ∪ {(⟨a, h.1⟩, ⟨b, h.2⟩)} else acc) ∅

/-- Convert a history line to an `Action`. -/
def mkAction (n : Nat) (kind : String) (a b : Nat) : Option (@Action (Fin n)) :=
  if ha : a < n then if hb : b < n then
    match kind with
    | "move" => some (.move ⟨a, ha⟩ ⟨b, hb⟩)
    | "del"  => some (.del  ⟨a, ha⟩ ⟨b, hb⟩)
    | _      => none
  else none else none

/-- Parse the action list from the input. -/
def parseActions (n : Nat) (raw : List (String × Nat × Nat)) :
    Except String (List (@Action (Fin n))) := do
  let mut out : List (@Action (Fin n)) := []
  for (kind, a, b) in raw do
    match mkAction n kind a b with
    | some act => out := out ++ [act]
    | none     => throw s!"Invalid history action: {kind} {a} {b}"
  return out

/-! ## Evaluation: history-based -/

/-- Execute a list of actions on a state, building an `HState`. -/
private def buildHState {M : @PreModel String} (S₀ : @State String M)
    (actions : List (@Action M.N)) : Option (@HState String M) :=
  go S₀ [] (by simp [History.isExecutable]) actions
where
  go (S₀ : @State String M) (σ : @History M.N) (hExec : History.isExecutable S₀ σ)
      (remaining : List (@Action M.N)) : Option (@HState String M) :=
    match remaining with
    | [] => some ⟨S₀, σ, hExec⟩
    | a :: rest =>
        if h : History.isExecutable S₀ (a :: σ) then go S₀ (a :: σ) h rest
        else none

private def evalHistory (input : InputFile) : Except String (List (String × Bool)) := do
  let n := input.nodes.map Prod.fst |>.foldl Nat.max 0 |>.succ
  let M := mkPreModel n input.nodes
  let rel := mkRelation n input.links
  if hs : input.start < n then
    let S₀ : @State String M := ⟨rel, ⟨input.start, hs⟩⟩
    let actions ← parseActions n input.history
    match buildHState S₀ actions with
    | none => throw "History is not executable from the given start state"
    | some hstate => do
        let mut results : List (String × Bool) := []
        for q in input.queries do
          let φ ← parseForm q |>.elim (throw s!"Failed to parse formula: {q}") pure
          let result := @decide (HState.eval hstate φ) (HState.eval_dec φ)
          results := results ++ [(q, result)]
        return results
  else throw s!"Start node {input.start} is out of range (max node id is {n - 1})"

/-! ## Evaluation: graph-based -/

/-- Execute a list of actions on a `GState`. -/
private def buildGState {M : @PreModel String} (S₀ : @State String M)
    (actions : List (@Action M.N)) : Option (@GState String M) :=
  go S₀.toGState actions
where
  go (G : @GState String M) : List (@Action M.N) → Option (@GState String M)
    | []        => some G
    | a :: rest => G.apply a >>= fun G' => go G' rest

private def evalGraph (input : InputFile) : Except String (List (String × Bool)) := do
  let n := input.nodes.map Prod.fst |>.foldl Nat.max 0 |>.succ
  let M := mkPreModel n input.nodes
  let rel := mkRelation n input.links
  if hs : input.start < n then
    let S₀ : @State String M := ⟨rel, ⟨input.start, hs⟩⟩
    let actions ← parseActions n input.history
    match buildGState S₀ actions with
    | none => throw "History is not executable from the given start state"
    | some gstate => do
        let mut results : List (String × Bool) := []
        for q in input.queries do
          let φ ← parseForm q |>.elim (throw s!"Failed to parse formula: {q}") pure
          let result := @decide (GState.eval gstate φ) (GState.eval_dec φ)
          results := results ++ [(q, result)]
        return results
  else throw s!"Start node {input.start} is out of range (max node id is {n - 1})"

/-! ## Entry point -/

/-- The two supported semantics. -/
inductive Mode | history | graph

def main (args : List String) : IO UInt32 := do
  let (mode, filename) ← match args with
    | ["--history", f] => pure (Mode.history, f)
    | ["--graph", f]   => pure (Mode.graph, f)
    | [f]              => pure (Mode.history, f) -- default to history
    | _ =>
        IO.eprintln "Usage: sabokcheck [--history|--graph] <input-file>"
        return 1
  let contents ← IO.FS.readFile filename
  let input ← match parseInputFile contents with
    | some i => pure i
    | none   => IO.eprintln "Error: Failed to parse input file."; return 1
  let check := match mode with | .history => evalHistory | .graph => evalGraph
  match check input with
  | .error e => IO.eprintln s!"Error: {e}"; return 1
  | .ok results =>
    for (_, result) in results do
      IO.println (if result then "TRUE" else "FALSE")
    return 0
