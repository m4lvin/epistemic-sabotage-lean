import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

-- The set of atomic propositions.
variable {P : Type}

-- TODO conversion functions:
-- def GState.to_HState
-- def GState.to_HState

-- TODO: correctness theorems:
-- ...
-- ...

/-- The two semantics have the same validities. -/
theorem same_validity : ∀ φ : @Form P, φ.historyValid ↔ φ.graphValid := by
  sorry
