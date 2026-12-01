module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Epistemic Sabotage Modal Logic -/

/-! ## Syntax -/

-- The set of atomic propositions.
variable {P : Type}

/-- Formulas -/
inductive Form : Type
| top : Form
| atom : P → Form
| neg : Form → Form
| conj : Form → Form → Form
| mov : Form → Form
| del : Form → Form
| K : Form → Form

-- propositional connectives:
def Form.imp (φ : @Form P) (φ2 : @Form P) := Form.neg (.conj φ (.neg φ2))
prefix:80 "~" => Form.neg
infixr:75 " ⋀ " => Form.conj
infixr:70 " ⇒ " => Form.imp

instance : Top (@Form P)  := ⟨.top⟩
instance : Bot (@Form P)  := ⟨~ .top⟩

-- modal operators:
def Form.movBox (φ : @Form P) : @Form P := .neg (.mov (.neg φ))
def Form.delBox (φ : @Form P) : @Form P := .neg (.del (.neg φ))
prefix:80 "◇" => Form.mov
prefix:80 "□" => Form.movBox
prefix:80 "✦" => Form.del
prefix:80 "▪" => Form.delBox
prefix:80 "𝕂" => Form.K

/-- Simple example to check that ◇ binds stronger than ⋀. -/
example : (◇ (Form.atom 1) ⋀ (Form.atom 2))
        = Form.conj (Form.mov (Form.atom 1)) (Form.atom 2) := by
  rfl

/-! ## Graphs, Models and Actions -/

/-- A valuation labels each node with a set of propositions. -/
def Valuation N := N → P → Bool

/-- A pre-model is a finite set `N` of enumerable nodes and a valuation `V`. -/
structure PreModel where
  N : Type
  N_decEq : DecidableEq N
  N_fin : Fintype N
  V : @Valuation P N

instance Model.instBEqProdN {M : @PreModel P} : BEq (M.N × M.N) := by
  have := M.N_decEq; exact instBEqProd

/-- A relation is a finite set of pairs.
Notes:
- Mathlib has `Relation = N → N → Prop` but we want decidability and easy deletion.
- Previously we used `List (N × N)` here which was nicer for computation but making
  the equivalence proof somewhat harder / annoying. -/
abbrev Relation N := Finset (N × N)

/-- A state (for standard SML) for a model is a pair: current relation + current location. -/
abbrev State (M : @PreModel P) := Relation M.N × M.N

/-- An action is either a move or a deletion. -/
inductive Action {N : Type}
| move (x y : N) : Action
| del (x y : N) : Action
deriving DecidableEq

/-! ## Histories -/

/-- A history is a list of actions. NOTE: the head is the newest/last action.
So σ = a₁ a₂ … aₙ in the paper is represented as [aₙ, …, a₂, a₁] here in Lean. -/
abbrev History {N} := List (@Action N)

/-- Apply a single `Action` to a `State`. -/
def State.apply {M : @PreModel P} : (Es : State M) → @Action M.N → Option (State M)
  | ⟨E, s⟩, .move x y =>
      have := M.N_decEq
      if x = s ∧ (x,y) ∈ E then .some ⟨E, y⟩ else none
  | ⟨E, s⟩, .del  x y =>
      have := M.N_decEq
      if (x,y) ∈ E then .some ⟨E.erase (x,y), s⟩ else none

/-- Execute history on a `State`.
Partial function because not all `History` values are executable. -/
def State.after {M : @PreModel P} : State M → @History M.N → Option (State M)
  | S, [] => .some S
  | S, (a :: rest) => after S rest >>= fun T => T.apply a

@[simp]
theorem State.after_nil : State.after S [] = some S := by
  simp [State.after]

abbrev History.isExecutable {M : @PreModel P} (S : State M) (σ : @History M.N) : Bool :=
  (S.after σ).isSome

@[simp]
theorem History.isExectuable_nil {M : @PreModel P} (S : State M) :
    History.isExecutable S [] = true := by
  simp [History.isExecutable, State.after]

theorem History.isExectuable_cons {M : @PreModel P} (S : State M) a rest :
    (History.isExecutable S (a :: rest) = true)
    ↔
    (   (History.isExecutable S rest = true)
      ∧ ((S.after rest) >>= fun T => (T.apply a)).isSome ) := by
  simp only [isExecutable, State.after, Option.bind_eq_bind, iff_and_self]
  apply Option.isSome_of_isSome_bind

theorem History.pre {M} {S : @State P M} {a : @Action M.N} {σ : @History M.N}
    (h : History.isExecutable S (a :: σ) = true) :
    σ.isExecutable S = true := by
  cases h : S.after σ <;> simp_all [Option.bind, History.isExecutable, State.after]

notation "⁻" o:arg => History.pre o

/-- The type of all valid (i.e. exectuable from S) histories. -/
abbrev State.ValidHist {M} (S : @State P M) : Type := { σ : @History M.N // σ.isExecutable S }

-- actually needed?
instance {M : @PreModel P} : DecidableEq (@History M.N)
  | σ1, σ2 => by have := M.N_decEq; apply instDecidableEqList

instance {M} {S : @State P M} : DecidableEq S.ValidHist
  | ⟨σ1,o1⟩, ⟨σ2,o2⟩ =>  if h : σ1=σ2 then isTrue (by grind) else isFalse (by grind)

/-! ## Tooling -/

class Semantics a where
  /-- Overloaded notation for semantics. -/
  satisfies : a → @Form P → Prop

infix:60 " ⊧ " => Semantics.satisfies
