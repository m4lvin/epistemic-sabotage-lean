import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

/-- Three vertices, each satisfying a unique atomic proposition. -/
def myModel : @PreModel Nat where
  N := Fin 3
  N_decEq := by exact instDecidableEqOfLawfulBEq
  all := [0,1,2]
  all_spec := by grind
  V := fun n p => n == p

/-- A line with a loop at the end. -/
def myRel : Relation (Fin 3) := [(0,1),(1,2),(2,2)]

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
#eval! (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).R
#eval! (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).R
-- This helped to pin down what was wrong in the definition of GState.apply :-)
