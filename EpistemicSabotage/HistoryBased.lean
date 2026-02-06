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

open History in
/-- Def 4 -/
def equiv {M : @Model P} {S₀ : State M} : S₀.ValidHist → S₀.ValidHist → Prop
  | ⟨[], _⟩ , ⟨[], _⟩ => True
  | ⟨.move x y :: σ, h1⟩, ⟨.move x' y' :: τ, h2⟩ => equiv ⟨σ, pre h1⟩ ⟨τ, pre h2⟩ ∧ x = x' ∧ y = y'
  | ⟨.del  x y :: σ, h1⟩, ⟨.del  x' y' :: τ, h2⟩ => equiv ⟨σ, pre h1⟩ ⟨τ, pre h2⟩
                                                    ∧   HState.see ⟨S₀, .del x  y  :: σ, h1⟩
                                                      = HState.see ⟨S₀, .del x' y' :: τ, h2⟩
  -- Following cases are missing in paper.
  | ⟨[], _⟩, ⟨ _ :: _, _⟩ => False
  | ⟨_ :: _, _⟩, ⟨ [], _⟩ => False
  | ⟨.move _ _ :: _, _⟩, ⟨ .del  _ _ :: _, _⟩ => False
  | ⟨.del  _ _ :: _, _⟩, ⟨ .move _ _ :: _, _⟩ => False
termination_by
  σ => σ.1.length

theorem equiv_symm {M : @Model P} {S₀ : State M} {σ τ : S₀.ValidHist} :
    equiv σ τ → equiv τ σ := by
  rcases σ with ⟨σ, σ_isExec⟩
  rcases τ with ⟨τ , τ_isExec⟩
  cases σ <;> cases τ <;> try (simp [equiv]; done)
  case cons.cons m1 σ m2 τ =>
  cases m1 <;> cases m2 <;> try simp [equiv]
  all_goals
    intro equ_before
    have IH := equiv_symm equ_before
    simp_all
termination_by σ.1.length

theorem equiv_trans {M : @Model P} {S₀ : State M} {ρ σ τ : S₀.ValidHist} :
    equiv ρ σ → equiv σ τ → equiv ρ τ := by
  rcases ρ with ⟨ρ, ρ_isExec⟩
  rcases σ with ⟨σ, σ_isExec⟩
  rcases τ with ⟨τ , τ_isExec⟩
  cases ρ <;> cases σ <;> cases τ <;> try (simp [equiv]; done)
  case cons.cons.cons r ρ s σ t τ =>
  cases r <;> cases s <;> cases t <;> simp [equiv]
  · intro rs_equ_before eqx eqy st_equ_before eqx2 eqy2
    have IH := equiv_trans rs_equ_before st_equ_before
    simp_all
  · intro rs_equ_before rs_same_see st_equ_before stsame_see
    have IH := equiv_trans rs_equ_before st_equ_before
    simp_all
termination_by σ.1.length

/-- The `equiv` is an equivalence relation. -/
theorem equiv_Equivalence {M : @Model P} {S₀ : State M} : Equivalence (@equiv P M S₀) := by
  refine ⟨?refl, equiv_symm, equiv_trans⟩
  · rintro ⟨σ, σ_isExec⟩
    induction σ
    · simp [equiv]
    case cons m σ IH =>
      cases m <;> simp [equiv] <;> apply IH

/-- Def 7: History-based semantics -/
def HState.eval {M : @Model P} (H : @HState P M) (φ : @Form P) : Prop :=
  match H with
  | ⟨S₀, σ, h⟩ =>
    match φ with
    | .atom p => M.V p H.loc = true
    | .neg φ => ¬ eval H φ
    | .conj φ₁ φ₂ => eval H φ₁ ∧ eval H φ₂
    | .mov φ => ∃ x y h', eval ⟨S₀, .move x y :: σ, h'⟩ φ
    | .del φ => ∃ x y h', eval ⟨S₀, .del  x y :: σ, h'⟩ φ
    | .K φ => ∀ vτ, equiv ⟨σ, h⟩ vτ → eval ⟨S₀, vτ.1, vτ.2⟩ φ

theorem exists_in_all_iff_exists {α} {all : List α} (all_spec : ∀ x, x ∈ all) {P : α → Prop} :
    (∃ x ∈ all, P x) ↔ (∃ x, P x) := by
  grind

def Decidable.of_exists_list_mem {α} {all : List α} (all_spec : ∀ x, x ∈ all) {P : α → Prop}
    (h : DecidablePred P) : Decidable (∃ x, P x) := by
  apply @decidable_of_iff (∃ x, P x) (∃ x ∈ all, P x)  (exists_in_all_iff_exists all_spec)

/-- Might be nice to have an actual exectuable model checker? Run examples? -/
instance eval_dec {N M H} φ : Decidable (@HState.eval N M H φ) := by
  cases φ <;> simp_all [HState.eval]
  · apply Bool.decEq
  case neg φ =>
    have := @eval_dec N M H φ
    exact instDecidableNot
  case conj φ1 φ2 =>
    have := @eval_dec N M H φ1
    have := @eval_dec N M H φ2
    exact instDecidableAnd
  case mov φ =>
    apply Decidable.of_exists_list_mem M.all_spec
    intro x
    simp
    apply Decidable.of_exists_list_mem M.all_spec
    intro y
    simp
    by_cases History.isExectuable H.S₀ (Action.move x y :: H.σ)
    · simp_all; apply eval_dec φ
    · apply isFalse; grind
  case del φ =>
    apply Decidable.of_exists_list_mem M.all_spec
    intro x
    simp
    apply Decidable.of_exists_list_mem M.all_spec
    intro y
    simp
    by_cases History.isExectuable H.S₀ (Action.del x y :: H.σ)
    · simp_all; apply eval_dec φ
    · apply isFalse; grind
  case K φ =>
    -- need Lemma about `equiv` having a finite image
    sorry

def Form.historyValid (φ : @Form P) : Prop := ∀ M, ∀ G : @HState P M, HState.eval G φ
