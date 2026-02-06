/-! # Epistemic Sabotage Modal Logic -/

/-! ## Syntax -/

-- The set of atomic propositions.
variable {P : Type}

/-- Formulas -/
inductive Form : Type
| atom : P → Form
| neg : Form → Form
| conj : Form → Form → Form
| mov : Form → Form
| del : Form → Form
| K : Form → Form

def Form.movBox (φ : @Form P) : @Form P := .neg (.mov (.neg φ))
def Form.delBox (φ : @Form P) : @Form P := .neg (.del (.neg φ))

notation "~" φ:arg => Form.neg φ
notation φ1:arg "⋀" φ2:arg => Form.mov φ1 φ2
notation "◇" φ:(arg-1) => Form.mov φ
notation "□" φ:(arg-1) => Form.movBox φ
notation "✦" φ:(arg-1) => Form.del φ
notation "▪" φ:(arg-1) => Form.delBox φ
notation "𝕂" φ:(arg-1) => Form.K φ

/-! ## Graphs, Models and Actions -/

/-- A valuation labels each node with a set of propositions. -/
def Valuation N := N → P → Bool

/-- A model is a finite set `N` of enumerable nodes and a valuation `V`. -/
structure Model where
  N : Type
  N_decEq : DecidableEq N
  all : List N
  all_spec : ∀ n, n ∈ all
  V : @Valuation N P

/-- A relation is a list of pairs.
(Mathlib has `Relation = N → N → Prop` but we want decidability and easy deletion. -/
abbrev Relation N := List (N × N)

/-- A state (for standard SML) for a model is a pair: current relation + current location. -/
def State (M : @Model P) := @Relation M.N × M.N

/-- An action is either a move or a deletion. -/
inductive Action {N : Type}
| move (x y : N) : Action
| del (x y : N) : Action

/-! ## Histories -/

/-- A history is a list of actions. NOTE: the head is the newest/last action.
So σ = a₁ a₂ … aₙ in the paper is represented as [aₙ, …, a₂, a₁] here in Lean. -/
def History {N} := List (@Action N)

/-- Def 2: apply a single `Action` to a `State`. -/
def State.apply {M : @Model P} : (Es : State M) → @Action M.N → Option (State M)
  | ⟨E, s⟩, .move x y =>
      have := M.N_decEq
      if x = s ∧ (x,y) ∈ E then .some ⟨E, y⟩ else none
  | ⟨E, s⟩, .del  x y =>
      have := M.N_decEq
      if (x,y) ∈ E then .some ⟨E.erase (x,y), s⟩ else none

/-- Execute history on a `State`.
Partial function because not all `History` values are executable. -/
def State.after {M : @Model P} : State M → @History M.N → Option (State M)
  | S, [] => .some S
  | S, (a :: rest) => after S rest >>= fun T => T.apply a

def History.isExectuable {M : @Model P} (S : State M) (σ : @History M.N) : Bool :=
  (S.after σ).isSome

@[simp]
theorem History.nil_isExectuable {M : @Model P} (S : State M) :
    History.isExectuable S [] = true := by
  simp [History.isExectuable, State.after]

theorem History.pre {M} {S: @State P M} {a : @Action M.N} {σ : @History M.N}
    (h : History.isExectuable S (a :: σ) = true) :
    σ.isExectuable S = true := by
  cases h : S.after σ <;> simp_all [Option.bind, History.isExectuable, State.after]

/-- The type of all valid (i.e. exectuable from S) histories. -/
def State.ValidHist {M} (S : @State P M) : Type := { σ : @History M.N // σ.isExectuable S }

/-! ## Tooling -/

class Semantics a where
  satisfies : a → @Form P → Prop

notation H:(arg-2) " ⊧ " φ:(arg-2) => Semantics.satisfies H φ
