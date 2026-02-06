import EpistemicSabotage.Basic

/-! # Graph-based Semantics for Epistemic Sabotage Modal Logic -/

-- The set of atomic propositions.
variable {P : Type}

/-- A graph state is a `State` called `S`, a list `R` of possible relations including `S`. -/
structure GState M where
  S : @State P M
  R : List (@Relation M.N)
  inc : S.1 ∈ R

/-- Which edges does traveller see here? -/
def see {M : @Model P} : @State P M → @Relation M.N
  | ⟨E, s⟩ => E.filter (fun (x,y) => have := M.N_decEq; s ∈ [x, y])

/-- Def 15: Updating a `GState` with a single `Action`. -/
def GState.apply {M : @Model P} : GState M → @Action M.N → Option (GState M)
  | ⟨S, R, inc⟩, .move x y =>
      S.apply (.move x y) >>= fun S' => -- problem here `>>=` does not give us a def/proof ...
        let R' := R.filter (fun E' => have := M.N_decEq; see ⟨S.1, S.2⟩ = see ⟨E', S.2⟩)
        let inc' : S'.fst ∈ R' := by unfold R'; simp_all; sorry -- ... which we want here.
        .some ⟨S', R', inc'⟩
  | ⟨S, R, inc⟩, .del  x y =>
      S.apply (.del x y) >>= fun S' =>
        let R' := R.map sorry -- This seems harder? needs modification!
        let inc' : S'.fst ∈ R' := sorry
        .some ⟨S', R', inc'⟩

/-- Execute a history on a graph state.
Partial function because not all `History` values are executable. -/
def GState.after {M : @Model P} : GState M → @History M.N → Option (GState M)
  | G, [] => .some G
  | G, (a :: rest) => after G rest >>= fun G' => G'.apply a

def GState.isReachable {M : @Model P} (G : GState M) : Prop :=
  ∃ S₀ σ, GState.after ⟨S₀, [S₀.1], by simp⟩ σ = .some G

/-- Def ??: Graph-based semantics -/
def GState.eval {M : @Model P} (G : @GState P M) : @Form P → Prop
  | .atom p => M.V p G.1.2
  | .neg φ => ¬ eval G φ
  | .conj φ₁ φ₂ => eval G φ₁ ∧ eval G φ₂
  | .mov φ => ∃ x y G', (G.apply (.move x y) = .some G') ∧ eval G' φ
  | .del φ => ∃ x y G', (G.apply (.del  x y) = .some G') ∧ eval G' φ
  | .K φ => ∀ E' ∈ G.R.attach, eval ⟨⟨E', G.S.2⟩, G.R, by grind⟩ φ

def Form.graphValid (φ : @Form P) : Prop := ∀ M, ∀ G : @GState P M, GState.eval G φ
