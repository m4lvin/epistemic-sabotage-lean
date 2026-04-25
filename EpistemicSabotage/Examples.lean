import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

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

#eval myS₀.toHState ⊧ ◇ ◇  p₂

#eval myS₀.toHState ⊧ 𝕂 ◇ ◇  p₂

#eval myS₀.toHState ⊧ ✦ ◇ ◇  p₂

#eval myS₀.toHState ⊧ ✦ 𝕂 ◇ ◇ p₂

-- using the graph-based semantics:

#eval myS₀.toGState ⊧ ◇ ◇  p₂

#eval myS₀.toGState  ⊧ 𝕂 ◇ ◇  p₂

#eval myS₀.toGState ⊧ ✦ ◇ ◇  p₂

#eval myS₀.toGState ⊧ ✦ 𝕂 ◇ ◇ p₂


instance : OfNat myModel.N 0 := ⟨0, by simp⟩
instance : OfNat myModel.N 1 := ⟨1, by simp⟩
instance : OfNat myModel.N 2 := ⟨2, by simp⟩

-- Some more debugging:

#eval! myS₀.toGState.afterV ⟨[.del 0 1], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂
#eval! myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂
#eval! myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂

-- The `see` values after both deletions are the same:
#eval! see (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).S
#eval! see (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).S
example : see (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).S
        = see (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).S := by rfl

-- After deleting (1,2) the formula ◇ ◇ p₂ is false, but not after deleting (2,2):
#eval! myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩ ⊧ ◇ ◇ p₂
#eval! myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩ ⊧ ◇ ◇ p₂
-- But traveller should NOT know this.

-- Inspecting the `R` values:
#eval! (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).κ
#eval! (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).κ
-- This helped to pin down what was wrong in the definition of GState.apply :-)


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

-- Now consider these two histories: (Note that we list histories backwards in Lean).
-- They lead to the same `State`:
#eval pS₀.after [ .del 2 3, .move 0 1, .del 1 2 ] -- some ([(0,1)], 1)
#eval pS₀.after [ .del 1 2, .move 0 1, .del 2 3 ] -- some ([(0,1)], 1)

-- But after the second action (move 0 1) traveller sees different edges:
#eval HState.see (⟨pS₀, [.move 0 1, .del 1 2], by decide⟩) -- [(0, 1)]
#eval HState.see (⟨pS₀, [.move 0 1, .del 2 3], by decide⟩) -- [(0,1), (1,2)]

-- And thus also the histories are not equivalent:
example : ¬ @equiv _ _ pS₀
              ⟨[ .del 2 3, .move 0 1, .del 1 2 ], by decide⟩
              ⟨[ .del 1 2, .move 0 1, .del 2 3 ], by decide⟩ := by
  unfold equiv equiv equiv
  simp only [equiv_refl, true_and, not_and, and_imp]
  decide

-- In the graph-based semantics we get:
#reduce pS₀.toGState
#reduce pS₀.toGState.after [ .del 2 3, .move 0 1, .del 1 2 ]
#reduce pS₀.toGState.after [ .del 1 2, .move 0 1, .del 2 3 ]

-- In particular after the third action we have *exactly the same graph state*:
example : pS₀.toGState.after [ .del 2 3, .move 0 1, .del 1 2 ]
       = pS₀.toGState.after [ .del 1 2, .move 0 1, .del 2 3 ] := by
  rfl -- including the same R (in paper now called κ)
