import EpistemicSabotage.HistoryBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

def myModel : @Model Nat where
  N := Fin 3
  N_decEq := by exact instDecidableEqOfLawfulBEq
  all := [0,1,2]
  all_spec := by grind
  V := fun n p => n == p

def myRel : Relation (Fin 3) := [(0,1),(1,2),(2,2)]

def myS₀ : State myModel := ⟨myRel, (0 : Fin 3)⟩

def myHState : @HState Nat (myModel) := ⟨myS₀, [], by simp⟩

#eval! myHState ⊧ ◇ ◇  p₂

#eval! myHState ⊧ 𝕂 ◇ ◇  p₂

#eval! myHState ⊧ ✦ ◇ ◇  p₂

#eval! myHState ⊧ ✦ 𝕂 ◇ ◇  p₂
