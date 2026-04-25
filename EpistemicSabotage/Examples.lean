import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

set_option linter.hashCommand false

/-- Three vertices, each satisfying a unique atomic proposition. -/
def myModel : @PreModel Nat where
  N := Fin 3
  N_decEq := by exact instDecidableEqOfLawfulBEq
  N_fin := Fin.fintype _
  V := fun n p => n == p

/-- A line with a loop at the end. -/
def myRel : Relation (Fin 3) := {(0,1),(1,2),(2,2)}

/-- Initial state with `0` as starting location. -/
def myS₀ : State myModel := ⟨myRel, (0 : Fin 3)⟩

-- using the history-based semantics:

#guard myS₀.toHState ⊧ ◇ ◇  p₂

#guard myS₀.toHState ⊧ 𝕂 ◇ ◇  p₂

#guard myS₀.toHState ⊧ ✦ ◇ ◇  p₂

#guard myS₀.toHState ⊧ ~ ✦ 𝕂 ◇ ◇ p₂

-- using the graph-based semantics:

#guard myS₀.toGState ⊧ ◇ ◇  p₂

#guard myS₀.toGState ⊧ 𝕂 ◇ ◇  p₂

#guard myS₀.toGState ⊧ ✦ ◇ ◇  p₂

#guard myS₀.toGState ⊧ ~ ✦ 𝕂 ◇ ◇ p₂

instance : OfNat myModel.N 0 := ⟨0, by simp⟩
instance : OfNat myModel.N 1 := ⟨1, by simp⟩
instance : OfNat myModel.N 2 := ⟨2, by simp⟩

set_option quotPrecheck false in
/-- We write `S♯L` for the graph state reached by executing L on S.
Note: `L` is reversed when using this notation, so it should be given in natural order. -/
notation S:arg "♯" L:arg => GState.afterV (State.toGState S) ⟨List.reverse L, by decide⟩

#guard myS₀♯[.del 0 1] ⊧ ~ 𝕂 ◇ ◇ p₂
#guard myS₀♯[.del 1 2] ⊧ ~ 𝕂 ◇ ◇ p₂
#guard myS₀♯[.del 2 2] ⊧ ~ 𝕂 ◇ ◇ p₂

-- The `see` values after each of these deletions:
/-- info: ∅ -/ #guard_msgs in
#eval! see (myS₀♯[.del 0 1]).S
/-- info: {(0, 1)} -/ #guard_msgs in
#eval! see (myS₀♯[.del 1 2]).S
/-- info: {(0, 1)} -/ #guard_msgs in
#eval! see (myS₀♯[.del 2 2]).S
example : see (myS₀♯[.del 1 2]).S = see (myS₀♯[.del 2 2]).S := by rfl

-- After deleting (1,2) the formula ◇ ◇ p₂ is false, but not after deleting (2,2):
#guard myS₀♯[.del 2 2] ⊧ ◇ ◇ p₂
#guard myS₀♯[.del 1 2] ⊧ ~ ◇ ◇ p₂

/-- But traveller does not know this, because the `κ` is the same -/
example : (myS₀♯[.del 1 2]).κ = (myS₀♯[.del 2 2]).κ := by rfl

/-- info: {{(0, 1), (2, 2)}, {(0, 1), (1, 2)}} -/ #guard_msgs in
#eval! (myS₀♯[.del 1 2]).κ
/-- info: {{(0, 1), (2, 2)}, {(0, 1), (1, 2)}} -/ #guard_msgs in
#eval! (myS₀♯[.del 2 2]).κ

/-! ## (no) perfect recall example -/

/-- Four vertices, each satisfying a unique atomic proposition. -/
def pModel : @PreModel Nat where
  N := Fin 4
  N_decEq := by exact instDecidableEqOfLawfulBEq
  N_fin := Fin.fintype _
  V := fun n p => n == p

instance : OfNat pModel.N k := ⟨Fin.ofNat 4 k⟩

/-- A line. -/
def pRel : Relation (Fin 4) := {(0,1),(1,2),(2,3)}

/-- Initial state with `0` as starting location. -/
def pS₀ : State pModel := ⟨pRel, (0 : Fin 4)⟩

/-! Now consider these two histories: (Note that here we need to list histories backwards).
-- They lead to the same `State`: -/

/-- info: some ({(0, 1)}, 1) -/ #guard_msgs in
#eval pS₀.after [ .del 2 3, .move 0 1, .del 1 2 ] -- some ([(0,1)], 1)
/-- info: some ({(0, 1)}, 1) -/ #guard_msgs in
#eval pS₀.after [ .del 1 2, .move 0 1, .del 2 3 ] -- some ([(0,1)], 1)

-- But after the second action (move 0 1) traveller sees different edges:
/-- info: {(0, 1)} -/ #guard_msgs in
#eval HState.see (⟨pS₀, [.move 0 1, .del 1 2], by decide⟩) -- [(0, 1)]
/-- info: {(0, 1), (1, 2)} -/ #guard_msgs in
#eval HState.see (⟨pS₀, [.move 0 1, .del 2 3], by decide⟩) -- [(0,1), (1,2)]

/-- And thus also the histories are not equivalent: -/
example : ¬ @equiv _ _ pS₀
              ⟨[ .del 2 3, .move 0 1, .del 1 2 ], by decide⟩
              ⟨[ .del 1 2, .move 0 1, .del 2 3 ], by decide⟩ := by
  unfold equiv equiv equiv
  simp only [equiv_refl, true_and, not_and, and_imp]
  decide

/-- But after the third action we have *exactly the same graph state*, including the same `κ`. -/
example :
    pS₀♯[ .del 1 2, .move 0 1, .del 2 3 ]
  = pS₀♯[ .del 2 3, .move 0 1, .del 1 2 ] := by rfl

/-! ## Knowledge is not preserved by moves -/

/-- Seven vertices, each satisfying a unique atomic proposition. -/
def sevenModel : @PreModel Nat where
  N := Fin 7
  N_decEq := by exact instDecidableEqOfLawfulBEq
  N_fin := Fin.fintype _
  V := fun n p => n == p

/-- The relation `0 <- 1 <- 2 <- 3 -> 4 -> 5 -> 6` -/
def sevenRel : Relation (Fin 7) := {(1,0), (2,1), (3,2), (3,4), (4,5), (5,6)}

/-- Initial state with `2` as starting location and `fiveRel`. -/
def sS₀ : State sevenModel := ⟨sevenRel, (3 : Fin 7)⟩

instance : OfNat sevenModel.N k := ⟨Fin.ofNat 7 k⟩

#guard sS₀♯[.del 1 0] ⊧ 𝕂 ◇ ◇ ◇ (⊤ : @Form Nat)

#guard sS₀♯[.del 1 0] ⊧ ~ ◇ 𝕂 ◇ ◇ (⊤ : @Form Nat)

set_option linter.style.nativeDecide false in
theorem invalid_know_move_then_move_know :
    ¬ ∀ φ : @Form Nat, Form.historyValid (𝕂 ◇ φ ⇒ ◇ 𝕂 φ) := by
  unfold Form.historyValid
  push_neg
  use ◇ ◇ ⊤
  use sevenModel, ⟨sS₀, [.del 1 0], by decide⟩
  rw [HState.eval_imp]
  native_decide -- ;-)
