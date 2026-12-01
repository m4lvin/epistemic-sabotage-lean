module

public import Mathlib.Data.Finset.Union

public import EpistemicSabotage.Basic
public import EpistemicSabotage.Decidable

@[expose] public section

/-! # Graph-based Semantics for Epistemic Sabotage Modal Logic -/

-- The set of atomic propositions.
variable {P : Type}

/-! ## Graph States -/

/-- A graph state is a `State` called `S`, a list `R` of possible relations including `S`. -/
structure GState M where
  S : @State P M
  κ : Finset (Relation M.N)
  inc : S.1 ∈ κ

/-- Singleton graph state. -/
def State.toGState {M} (S₀ : @State P M) : @GState P M := ⟨S₀, {S₀.1}, by simp⟩

/-- The singelton graph state for S. -/
notation S "⋯" => State.toGState S

/-- Which edges does traveller see here? -/
def see {M : @PreModel P} : @State P M → Relation M.N
  | ⟨E, s⟩ => have := M.N_decEq; E.filter (fun xy => s = xy.1 ∨ s = xy.2)

/-- Def 15: Updating a `GState` with a single `Action`. -/
def GState.apply {M : @PreModel P} : GState M → @Action M.N → Option (GState M)
  | ⟨S, κ, inc⟩, .move x y =>
      match h : S.apply (.move x y) with
      | .none => .none
      | .some S' =>
        let κ' := have := M.N_decEq; κ.filter (fun E' => see S' = see ⟨E', S'.2⟩)
        let inc' : S'.fst ∈ κ' := by simp_all [κ', State.apply]; grind [List.Perm.refl]
        .some ⟨S', κ', inc'⟩
  | ⟨S, κ, inc⟩, .del x y =>
      match h : S.apply (.del x y) with
      | .none => .none
      | .some S' =>
        let κ' :=
          have := M.N_decEq;
          (κ.biUnion (fun R => -- for any R ∈ κ consider any edges for deletion ...
            R.image (fun x'y' => R.erase x'y'))
          ).filter (see S' = see ⟨·, S.2⟩) -- ... but restrict to to same `see`.
        let inc' : S'.fst ∈ κ' := by
          simp only [Lean.Elab.WF.paramLet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
            Prod.exists, κ']
          constructor
          · refine ⟨S.fst, inc, x, y, ?_⟩
            unfold State.apply at h
            grind
          · simp_all [State.apply]
            grind [List.Perm.refl]
        .some ⟨S', κ', inc'⟩

@[grind .]
theorem GState.apply_isSome_iff_State_apply {G : GState M} :
    (G.S.apply a).isSome ↔ (G.apply a).isSome := by
  rcases G with ⟨S, κ, inc⟩
  cases a <;> simp <;> grind [GState.apply]

theorem GState.apply_some_then_State_apply_some {G : GState M} :
    G.apply a = some F → G.S.apply a = some F.S := by
  rcases G with ⟨S, κ, inc⟩
  cases a <;> simp <;> grind [GState.apply]

/-- Execute a history on a graph state.
Partial function because not all `History` values are executable. -/
def GState.after {M : @PreModel P} : GState M → @History M.N → Option (GState M)
  | G, [] => .some G
  | G, (a :: rest) => GState.after G rest >>= fun G' => G'.apply a

@[grind .]
theorem GState.after_cons :
    GState.after G (a :: rest) = (GState.after G rest) >>= (GState.apply · a) := by
  grind [GState.after]

theorem GState.after_some_then_State_after_some {G F : GState M} :
    G.after σ = some F → G.S.after σ = some F.S := by
  induction σ generalizing F <;> simp [GState.after, State.after]
  · grind
  case cons a rest IH =>
    intro hyp
    simp only [Option.bind] at hyp
    grind [GState.apply_some_then_State_apply_some]

theorem GState.after_isSome_iff_State_after_isSome {M : @PreModel P} {G : GState M} σ :
    (G.after σ).isSome ↔ (G.S.after σ).isSome := by
  cases σ
  · simp [GState.after, State.after]
  case cons a rest =>
    simp only [after, Option.bind_eq_bind, State.after, Bool.coe_iff_coe]
    cases h : G.after rest
    case none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, Option.bind_eq_none_iff]
      intro S
      have IH := @GState.after_isSome_iff_State_after_isSome M G rest
      grind
    case some preG =>
      have IH := (@GState.after_isSome_iff_State_after_isSome M G rest).mp (by simp_all)
      rw [GState.after_some_then_State_after_some h]
      grind [GState.apply_isSome_iff_State_apply]

theorem GState.after_isSome_of_ValidHist {M : @PreModel P} (G : GState M)
    (σ : @State.ValidHist P M G.S) : (GState.after G σ.val).isSome := by
  rcases σ with ⟨σ,h⟩
  unfold History.isExecutable at h
  rw [@after_isSome_iff_State_after_isSome]
  exact h

def GState.isReachable {M : @PreModel P} (G : GState M) : Prop :=
  ∃ S₀ σ, GState.after ⟨S₀, {S₀.1}, by simp⟩ σ = .some G

/-- Execute a valid history on a graph state. -/
def GState.afterV {M : @PreModel P} : (G : GState M) → @State.ValidHist P M G.S → GState M
  | G, ⟨σ,h⟩ => match h' : G.after σ with
      | some G' => G'
      | none => by exfalso; have := @GState.after_isSome_of_ValidHist _ M G ⟨σ,h⟩; grind


/-! ## Nicer Notation -/

@[app_unexpander GState.mk]
meta def unexpandGStateMk : Lean.PrettyPrinter.Unexpander
  | `($_ $S $κ $inc) => `(⟨$S, $κ, $inc⟩)
  | _ => throw ()

/-- We write `G⌈σ⌉` for `GState.afterV G σ`. -/
notation G "⌈" σ "⌉" => GState.afterV G σ

@[app_unexpander GState.afterV]
meta def unexpandGStateAfterV : Lean.PrettyPrinter.Unexpander
  | `($_ $G $σ) => `($G⌈$σ⌉)
  | _ => throw ()

/-! ## Helper Lemmas -/

@[simp]
theorem GState.afterV_nil : GState.afterV G ⟨[],h⟩ = G := by
  unfold GState.afterV
  simp [GState.after]

@[grind .]
theorem GState.afterV_def_of_eq_some {M : @PreModel P} {G : @GState P M} {S : State M} {inc σ}
    (def_G : GState.after ⟨S, {S.1}, inc⟩ σ = some G) h
    : GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ, h⟩ = G := by
  grind [afterV]

@[grind .]
theorem GState.afterV_def_then_eq_some {M : @PreModel P} {G : @GState P M} {S : State M} {inc σ}
    h (def_G : GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ, h⟩ = G)
    : GState.after ⟨S, {S.1}, inc⟩ σ = some G := by
  grind [afterV]

@[grind .]
theorem afterV_apply_eq_afterV_cons {G : GState M} h :
    (G.afterV ⟨rest, History.pre h⟩).apply a = some (G.afterV ⟨a :: rest, h⟩)  := by
  conv => right; unfold GState.afterV; simp
  split
  next G' heq =>
    rcases G' with ⟨S', κ', inc'⟩
    simp only [GState.after, Option.bind_eq_bind] at heq
    unfold GState.afterV
    have := @GState.apply_some_then_State_apply_some _ M a
    grind
  · exfalso
    have := @GState.after_isSome_of_ValidHist _ M G ⟨a :: rest, h⟩
    grind

@[grind .]
theorem afterV_S_apply_eq_afterV_cons_S {G : GState M} h :
    (G.afterV ⟨rest, History.pre h⟩).S.apply a = some (G.afterV ⟨a :: rest, h⟩).S  := by
  conv => right; unfold GState.afterV; simp
  split
  next G' heq =>
    rcases G' with ⟨S', κ', inc'⟩
    simp only [GState.after, Option.bind_eq_bind] at heq
    unfold GState.afterV
    have := @GState.apply_some_then_State_apply_some _ M a
    grind
  · exfalso
    have := @GState.after_isSome_of_ValidHist _ M G ⟨a :: rest, h⟩
    grind

@[grind .]
theorem afterV_S_eq_after_get {M : @PreModel P} {S} {σ : @History M.N} {inc} {h} :
    (GState.afterV { S := S, κ := {S.fst}, inc := inc } ⟨σ, h⟩).S = (S.after σ).get h := by
  induction σ <;> simp only [GState.afterV_nil, State.after_nil, Option.get_some] at *
  case cons a rest IH =>
    specialize @IH (History.pre h)
    grind [State.after]

@[simp]
theorem some_afterV_S_eq_after {M : @PreModel P} {S} {σ : @History M.N} {inc} {h} :
    some (GState.afterV { S := S, κ := {S.fst}, inc := inc } ⟨σ, h⟩).S = S.after σ := by
  induction σ <;> simp only [GState.afterV_nil, State.after_nil] at *
  case cons a rest IH =>
    specialize @IH (History.pre h)
    grind

@[simp]
theorem GSTate.afterV_isReachable :
    (GState.afterV ⟨S₀, {S₀.1}, inc⟩ ⟨σ, h⟩).isReachable := by
  unfold GState.isReachable
  refine ⟨S₀, σ, ?_⟩
  apply GState.afterV_def_then_eq_some
  · simp
  · exact h

/-- Computing the set κ after a move. -/
theorem GState.apply_move_κ {G : GState M} {x y : M.N} {G' : GState M}
    (h : G.apply (.move x y) = some G') :
    G'.κ = (have := M.N_decEq; G.κ.filter (fun E' => see G'.S = see ⟨E', G'.S.2⟩)) := by
  rcases G with ⟨S, κ, inc⟩; unfold GState.apply at h; grind

/-- Computing the set κ after a deletion. -/
theorem GState.apply_del_κ {G : GState M} {x y : M.N} {G' : GState M}
    (h : G.apply (.del x y) = some G') :
    G'.κ = (have := M.N_decEq;
      (G.κ.biUnion (fun R => R.image (fun x'y' => R.erase x'y'))).filter
        (fun E' => see G'.S = see ⟨E', G.S.2⟩)) := by
  rcases G with ⟨S, κ, inc⟩; unfold GState.apply at h; grind

/-! ## Semantics -/

/-- Graph-based semantics -/
def GState.eval {M : @PreModel P} (G : @GState P M) : @Form P → Prop
  | .top => True
  | .atom p => M.V G.S.2 p
  | .neg φ => ¬ eval G φ
  | .conj φ₁ φ₂ => eval G φ₁ ∧ eval G φ₂
  | .mov φ => ∃ x y G', (G.apply (.move x y) = .some G') ∧ eval G' φ
  | .del φ => ∃ x y G', (G.apply (.del  x y) = .some G') ∧ eval G' φ
  | .K φ => ∀ E' ∈ G.κ.attach, eval ⟨⟨E'.val, G.S.2⟩, G.κ, E'.property⟩ φ

/-- Validity in the Graph-based Semantics -/
def Form.graphValid (φ : @Form P) : Prop := ∀ M, ∀ G : @GState P M, GState.eval G φ

def Form.graphReachableValid (φ : @Form P) : Prop :=
  ∀ M, ∀ G : @GState P M, G.isReachable → GState.eval G φ

instance {M : @PreModel P} : @Semantics P (@GState P M) := ⟨GState.eval⟩

/-- Given a state, evaluate a formula on its singleton graph state.
Not an `instance : Semantics State` because `instSemanticsState` is already in HistoryBased.lean. -/
def State.evalAsGState {M} (S₀ : @State P M) : @Form P → Prop := GState.eval S₀.toGState

/-! ## Decidability / Model Checking -/

/-- Model checker for the graph-based semantics. -/
instance GState.eval_dec {P M G} φ : Decidable (@GState.eval P M G φ) := by
  cases φ
  case top => exact instDecidableTrue
  case atom => apply Bool.decEq
  case neg φ =>
    have IH := @eval_dec P M G φ
    exact instDecidableNot
  case conj φ1 φ2 =>
    have IH1 := @eval_dec P M G φ1
    have IH2 := @eval_dec P M G φ2
    exact instDecidableAnd
  case mov φ =>
    unfold eval
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro x
    simp only
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro y
    simp only
    cases G.apply (Action.move x y)
    · simp only [reduceCtorEq, false_and, exists_false]; exact instDecidableFalse
    · simp only [Option.some.injEq, exists_eq_left']; apply eval_dec φ
  case del φ =>
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro x
    simp only
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro y
    simp only
    cases G.apply (Action.del x y)
    · simp only [reduceCtorEq, false_and, exists_false]; exact instDecidableFalse
    · simp only [Option.some.injEq, exists_eq_left']; apply eval_dec φ
  case K φ =>
    have IH := fun G => @eval_dec P M G φ
    simp only [eval, Finset.mem_attach, forall_const, Subtype.forall]
    apply @Finset.decidableDforallFinset (Relation M.N) G.κ
      (fun E' E'_in => GState.eval _ φ)
      (fun E' E'_in => IH _)

instance (G : @GState P M) : Decidable (@Semantics.satisfies P _ _ G φ) :=
  GState.eval_dec φ
