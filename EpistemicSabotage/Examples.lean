import EpistemicSabotage.HistoryBased

notation "p₀" => Form.atom 0
notation "p₁" => Form.atom 1
notation "p₂" => Form.atom 2

def myModel : @Model Nat where
  N := Fin 3
  hN := by exact instDecidableEqOfLawfulBEq
  all := [0,1,2]
  all_spec := by grind
  V := fun n p => n == p

def myRel : Relation (Fin 3) := [(0,1),(1,2)]

def myS₀ : State myModel := ⟨myRel, (0 : Fin 3)⟩

def myHState : @HState Nat (myModel) := ⟨myS₀, [], by simp⟩

def myForm := ◇◇▪p₂

-- #eval myHState.eval myForm -- works, but still needs sorry-free `K` decidability
