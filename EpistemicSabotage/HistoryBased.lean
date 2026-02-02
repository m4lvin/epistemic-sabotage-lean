import EpistemicSabotage.Basic

/-! # History-based Semantics for Epistemic Sabotage Modal Logic -/

-- The set of atomic propositions.
variable {P : Type}

/-- A history state is an initial `State` called `S₀` with an exectuable `History` called `σ`. -/
structure HState M where
  S₀ : @State P M
  σ : @History M.N
  isExec : σ.isExectuable S₀

/-- The current point after the history is executed. -/
def now {M : @Model P} : HState M → State M
  | ⟨S, σ, h⟩ => match _ : (S.after σ) with
    | none => by exfalso; simp_all [History.isExectuable]
    | some p => p

/-- The still remaining edges. -/
def links {M : @Model P} : @HState P M → @Relation M.N := Prod.fst ∘ now

/-- The current location of traveller. -/
def HState.loc {M : @Model P} : @HState P M → M.N := Prod.snd ∘ now

def HState.see {M : @Model P} : @HState P M → @Relation M.N
  | ⟨S, σ, h⟩ => S.1.filter (fun (x,y) => have := M.hN; loc ⟨S, σ, h⟩ ∈ [x, y])

/-- Def 4 -/
def equiv {M : @Model P} {S₀ : State M} : S₀.ValidHist → S₀.ValidHist → Prop
  | ⟨[], _⟩ , ⟨[], _⟩ => True
  | ⟨.move x y :: σ, h1⟩, ⟨.move x' y' :: τ, h2⟩ => equiv ⟨σ, h1.pre⟩ ⟨τ, h2.pre⟩ ∧ x = x' ∧ y = y'
  | ⟨.del  x y :: σ, h1⟩, ⟨.del  x' y' :: τ, h2⟩ => equiv ⟨σ, h1.pre⟩ ⟨τ, h2.pre⟩
                                                    ∧   HState.see ⟨S₀, .del x  y  :: σ, h1⟩
                                                      = HState.see ⟨S₀, .del x' y' :: τ, h2⟩
  -- Following cases are missing in paper.
  | ⟨[], _⟩, ⟨ _ :: _, _⟩ => False
  | ⟨_ :: _, _⟩, ⟨ [], _⟩ => False
  | ⟨.move _ _ :: _, _⟩, ⟨ .del  _ _ :: _, _⟩ => False
  | ⟨.del  _ _ :: _, _⟩, ⟨ .move _ _ :: _, _⟩ => False
termination_by
  σ => σ.1.length

/-- The `equiv` is an equivalence relation. -/
theorem equiv_Equivalence  {M : @Model P} {S₀ : State M} : Equivalence (@equiv P M S₀) := by
  refine ⟨?refl, ?symm, ?trans⟩
  · sorry
  · sorry
  · sorry

/-- Def 7: History-based semantics -/
def HState.eval {M : @Model P} (H : @HState P M) (φ : @Form P) : Prop :=
  match H with
  | ⟨S₀, σ, h⟩ =>
    match φ with
    | .atom p => M.V p H.loc
    | .neg φ => ¬ eval H φ
    | .conj φ₁ φ₂ => eval H φ₁ ∧ eval H φ₂
    | .mov φ => ∃ x y h', eval ⟨S₀, .move x y :: σ, h'⟩ φ
    | .del φ => ∃ x y h', eval ⟨S₀, .del  x y :: σ, h'⟩ φ
    | .K φ => ∀ vτ, equiv ⟨σ, h⟩ vτ → eval ⟨S₀, vτ.1, vτ.2⟩ φ

/-- Might be nice to have an actual exectuable model checker? Run examples? -/
instance : Decidable (@HState.eval N decEqV H φ) := by sorry -- TODO

def Form.historyValid (φ : @Form P) : Prop := ∀ M, ∀ G : @HState P M, HState.eval G φ
