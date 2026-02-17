import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

/-- Three vertices, each satisfying a unique atomic proposition. -/
def myModel : @Model Nat where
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

#eval myS₀.toGState ⊧ ✦ 𝕂 ◇ ◇ p₂ -- ?!?!?!?!?!?!? PROBLEM
-- This says true but should be false! -/


instance : OfNat myModel.N 0 := ⟨0, by simp⟩
instance : OfNat myModel.N 1 := ⟨1, by simp⟩
instance : OfNat myModel.N 2 := ⟨2, by simp⟩

-- Some more debugging attempts:

#eval! myS₀.toGState.afterV ⟨[.del 0 1], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂

#eval! myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂

#eval! myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩ ⊧ 𝕂 ◇ ◇ p₂
-- Only the third is true, so this is the witness for ✦ in `✦ 𝕂 ◇ ◇ p₂` above.

-- Difference between last two is strange!
-- How does traveller know the difference?

-- Notable the `see` values after both deletions are the same:
#eval! see (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).S
#eval! see (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).S

example : see (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).S
        = see (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).S := by rfl

-- It makes sense that after deleting (1,2) the formula ◇ ◇ p₂ is false:
#eval! myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩ ⊧ ◇ ◇ p₂
#eval! myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩ ⊧ ◇ ◇ p₂
-- But traveller should NOT know this.

-- Wait, what are the `R` values?
#eval! (myS₀.toGState.afterV ⟨[.del 1 2], by decide⟩).R
#eval! (myS₀.toGState.afterV ⟨[.del 2 2], by decide⟩).R
-- Aha, these are both singletons but we would expect them to both also contain each other!!
