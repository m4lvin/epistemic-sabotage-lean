import EpistemicSabotage.Basic
import EpistemicSabotage.Decidable

/-! # Graph-based Semantics for Epistemic Sabotage Modal Logic -/

-- The set of atomic propositions.
variable {P : Type}

/-! ## Graph States -/

/-- A graph state is a `State` called `S`, a list `R` of possible relations including `S`. -/
structure GState M where
  S : @State P M
  R : List (@Relation M.N)
  inc : S.1 ∈ R

/-- Which edges does traveller see here? -/
def see {M : @Model P} : @State P M → @Relation M.N
  | ⟨E, s⟩ => E.filter (fun (x,y) => have := M.N_decEq; s ∈ [x, y])

/-- We define ~ here because (so far) we do not use Mathlib. -/
infixl:50 " ~ " => List.Perm

/-- Def 15: Updating a `GState` with a single `Action`. -/
def GState.apply {M : @Model P} : GState M → @Action M.N → Option (GState M)
  | ⟨S, R, inc⟩, .move x y =>
      match h : S.apply (.move x y) with
      | .none => .none
      | .some S' =>
        let R' := R.filter (fun E' => have := M.N_decEq; see S' ~ see ⟨E', S'.2⟩)
        let inc' : S'.fst ∈ R' := by simp_all [R', State.apply]; grind [List.Perm.refl]
        .some ⟨S', R', inc'⟩
  | ⟨S, R, inc⟩, .del  x y =>
      match h : S.apply (.del x y) with
      | .none => .none
      | .some S' =>
        -- Some extra annotation here to use exact same BEq instance as in `State.apply`.
        let R' := (R.map (@List.erase _
          (@instBEqProd _ _ (@instBEqOfDecidableEq _ M.N_decEq) (@instBEqOfDecidableEq _ M.N_decEq))
          · (x,y))
          ).filter (have := M.N_decEq; see S' ~ see ⟨·, S.2⟩)
        let inc' : S'.fst ∈ R' := by simp_all [R', State.apply]; grind [List.Perm.refl]
        .some ⟨S', R', inc'⟩

/-- Execute a history on a graph state.
Partial function because not all `History` values are executable. -/
def GState.after {M : @Model P} : GState M → @History M.N → Option (GState M)
  | G, [] => .some G
  | G, (a :: rest) => after G rest >>= fun G' => G'.apply a

def GState.isReachable {M : @Model P} (G : GState M) : Prop :=
  ∃ S₀ σ, GState.after ⟨S₀, [S₀.1], by simp⟩ σ = .some G

/-! ## Semantics -/

/-- Def 16: Graph-based semantics -/
def GState.eval {M : @Model P} (G : @GState P M) : @Form P → Prop
  | .atom p => M.V p G.1.2
  | .neg φ => ¬ eval G φ
  | .conj φ₁ φ₂ => eval G φ₁ ∧ eval G φ₂
  | .mov φ => ∃ x y G', (G.apply (.move x y) = .some G') ∧ eval G' φ
  | .del φ => ∃ x y G', (G.apply (.del  x y) = .some G') ∧ eval G' φ
  | .K φ => ∀ E' ∈ G.R.attach, eval ⟨⟨E'.1, G.S.2⟩, G.R, E'.2⟩ φ

def Form.graphValid (φ : @Form P) : Prop := ∀ M, ∀ G : @GState P M, GState.eval G φ

instance {M : @Model P} : @Semantics P (@GState P M) := ⟨GState.eval⟩

/-- Singleton graph state. -/
def State.toGState {M} (S₀ : @State P M) : @GState P M := ⟨S₀, [S₀.1], by simp⟩

/-- Given a state, evaluate a formula on its singleton graph state.
Not an `instance : Semantics State` because `instSemanticsState` is already in HistoryBased.lean. -/
def State.evalAsGState {M} (S₀ : @State P M) : @Form P → Prop := GState.eval S₀.toGState

/-! ## Decidability / Model Checking -/

/-- Model checker for the graph-based semantics. -/
instance GState.eval_dec {P M G} φ : Decidable (@GState.eval P M G φ) := by
  cases φ
  · apply Bool.decEq
  case neg φ =>
    have IH := @eval_dec P M G φ
    exact instDecidableNot
  case conj φ1 φ2 =>
    have IH1 := @eval_dec P M G φ1
    have IH2 := @eval_dec P M G φ2
    exact instDecidableAnd
  case mov φ =>
    apply Decidable.exists_of_list_mem M.all_spec
    intro x
    simp
    apply Decidable.exists_of_list_mem M.all_spec
    intro y
    simp
    cases G.apply (Action.move x y)
    · simp; exact instDecidableFalse
    · simp; apply eval_dec φ
  case del φ =>
    apply Decidable.exists_of_list_mem M.all_spec
    intro x
    simp
    apply Decidable.exists_of_list_mem M.all_spec
    intro y
    simp
    cases G.apply (Action.del x y)
    · simp; exact instDecidableFalse
    · simp; apply eval_dec φ
  case K φ =>
    have IH := fun G => @eval_dec P M G φ
    have := @Decidable.forall_attach_list (Relation M.N) G.R
      (fun E' => GState.eval ⟨⟨E'.1, G.S.2⟩, G.R, E'.2⟩ φ) (fun E' => IH _)
    simp only [GState.eval, List.mem_attach, forall_const, Subtype.forall]
    apply this

instance (G : @GState P M) : Decidable (@Semantics.satisfies P _ _ G φ) :=
  GState.eval_dec φ
