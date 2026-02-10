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
-- says true but above says false :-/
