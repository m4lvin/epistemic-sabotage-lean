import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Convert

import EpistemicSabotage.Basic
import EpistemicSabotage.Decidable

/-! # History-based Semantics for Epistemic Sabotage Modal Logic -/

-- The set of atomic propositions.
variable {P : Type}

/-! ## History States -/

/-- A *history state* is an initial `State` called `S₀` with an exectuable `History` called `σ`. -/
structure HState M where
  /-- The initial state. -/
  S₀ : @State P M
  /-- The history. -/
  σ : @History M.N
  /-- Proof that the history is executable. -/
  isExec : σ.isExecutable S₀

/-- The current `State` after the history is executed. -/
@[grind .]
def now {M : @PreModel P} : HState M → State M
  | ⟨S, σ, h⟩ => match _ : (S.after σ) with
    | none => by exfalso; simp_all [History.isExecutable]
    | some p => p

@[simp]
theorem now_nil : now ⟨S, [], h⟩ = S := by simp [now, State.after]

theorem now_cons :
    now ⟨S, a ::rest, h⟩ = ((now ⟨S, rest, History.pre h⟩).apply a).get h' := by
  grind [State.after, now]

/-- The still remaining edges. -/
def HState.links {M : @PreModel P} : @HState P M → @Relation M.N := Prod.fst ∘ now

/-- The current location of traveller. -/
def HState.loc {M : @PreModel P} : @HState P M → M.N := Prod.snd ∘ now

/-- Edges currently visible for traveller. -/
def HState.see {M : @PreModel P} : @HState P M → @Relation M.N
  | H@⟨S, σ, h⟩ =>
      have := M.N_decEq
      (now H).1.filter (fun (x,y) => loc ⟨S, σ, h⟩ ∈ [x, y])

/-! ## Epistemic Accessibility Relation -/

open History in
/-- Def 4 -/
def equiv {M : @PreModel P} {S₀ : State M} : S₀.ValidHist → S₀.ValidHist → Prop
  | ⟨[], _⟩ , ⟨[], _⟩ => True
  | ⟨.move x y :: σ, h1⟩, ⟨.move x' y' :: τ, h2⟩ => equiv ⟨σ, pre h1⟩ ⟨τ, pre h2⟩ ∧ x = x' ∧ y = y'
                                                    ∧   HState.see ⟨S₀, .move x  y  :: σ, h1⟩
                                                      = HState.see ⟨S₀, .move x' y' :: τ, h2⟩
  | ⟨.del  x y :: σ, h1⟩, ⟨.del  x' y' :: τ, h2⟩ => equiv ⟨σ, pre h1⟩ ⟨τ, pre h2⟩
                                                    ∧   HState.see ⟨S₀, .del x  y  :: σ, h1⟩
                                                      = HState.see ⟨S₀, .del x' y' :: τ, h2⟩
  -- Following cases are missing in paper.
  | ⟨[], _⟩, ⟨ _ :: _, _⟩ => False
  | ⟨_ :: _, _⟩, ⟨ [], _⟩ => False
  | ⟨.move _ _ :: _, _⟩, ⟨ .del  _ _ :: _, _⟩ => False
  | ⟨.del  _ _ :: _, _⟩, ⟨ .move _ _ :: _, _⟩ => False
termination_by
  σ => σ.val.length

@[simp]
theorem equiv_refl {M : @PreModel P} {S₀ : State M} (σ : S₀.ValidHist) :
    equiv σ σ := by
  rcases σ with ⟨σ, σ_isExec⟩
  induction σ
  · simp [equiv]
  case cons m σ IH =>
    cases m <;> simp only [equiv, and_self, and_true] <;> apply IH

theorem equiv_symm {M : @PreModel P} {S₀ : State M} {σ τ : S₀.ValidHist} :
    equiv σ τ → equiv τ σ := by
  rcases σ with ⟨σ, σ_isExec⟩
  rcases τ with ⟨τ, τ_isExec⟩
  cases σ <;> cases τ <;> try simp [equiv]
  case cons.cons m1 σ m2 τ =>
  cases m1 <;> cases m2 <;> try simp only [equiv, and_imp, imp_self]
  all_goals
    intro equ_before
    have IH := equiv_symm equ_before
    simp_all
termination_by σ.val.length

theorem equiv_trans {M : @PreModel P} {S₀ : State M} {ρ σ τ : S₀.ValidHist} :
    equiv ρ σ → equiv σ τ → equiv ρ τ := by
  rcases ρ with ⟨ρ, ρ_isExec⟩
  rcases σ with ⟨σ, σ_isExec⟩
  rcases τ with ⟨τ, τ_isExec⟩
  cases ρ <;> cases σ <;> cases τ <;> try simp [equiv]
  case cons.cons.cons r ρ s σ t τ =>
  cases r <;> cases s <;> cases t <;> simp only [equiv, and_imp, imp_false, implies_true, not_and,
    IsEmpty.forall_iff, not_false_eq_true]
  · intro rs_equ_before eqx eqy st_see_eq st_equ_before eqx2 eqy2
    have IH := equiv_trans rs_equ_before st_equ_before
    simp_all
  · intro rs_equ_before rs_see_eq st_equ_before st_see_eq
    have IH := equiv_trans rs_equ_before st_equ_before
    simp_all
termination_by σ.val.length

/-- The `equiv` is an equivalence relation. -/
theorem equiv_Equivalence {M : @PreModel P} {S₀ : State M} : Equivalence (@equiv P M S₀) := by
  refine ⟨equiv_refl, equiv_symm, equiv_trans⟩

@[simp]
theorem equiv_nil : equiv ⟨[], h⟩ τ ↔ τ = ⟨[],h⟩ := by
  rcases τ with ⟨τ, ht⟩
  unfold equiv
  grind

-- NOTE / IDEA: refactor `HState` and `now` to avoid unpacking σ into ⟨σ,h⟩ ?

/-! ## Various Helper Lemmas -/

theorem now_eq_after {S : State M} {σ : @History M.N} {h : History.isExecutable S σ = true} :
    some (now ⟨S, σ, h⟩) = S.after σ := by
  unfold now; split
  next heq => subst_eqs; split <;> simp_all [History.isExecutable]

theorem now_eq_get {S : State M} {σ : @History M.N} {h : History.isExecutable S σ = true} :
    (now ⟨S, σ, h⟩) = (S.after σ).get h := by
  grind [now]

theorem State.apply_move_snd {S : State M} {x y : M.N} {S' : State M}
    (h : S.apply (.move x y) = some S') : S'.2 = y := by
  unfold State.apply at h
  grind

theorem State.apply_del_snd {S : State M} {x y : M.N} {S' : State M}
    (h : S.apply (.del x y) = some S') : S'.2 = S.2 := by
  unfold State.apply at h
  grind

theorem now_cons_snd_move {S : State M} {x y : M.N} {σ : @History M.N}
    {h : History.isExecutable S (.move x y :: σ) = true} :
    (now ⟨S, .move x y :: σ, h⟩).2 = y := by
  convert State.apply_move_snd _
  · exact now ⟨ S, σ, History.pre h ⟩
  · exact x;
  rw [ now_eq_get, now_eq_get ]
  simp +decide [ State.after ]

theorem now_cons_snd_del {S : State M} {x y : M.N} {σ : @History M.N}
    {h : History.isExecutable S (.del x y :: σ) = true} :
    (now ⟨S, .del x y :: σ, h⟩).2 = (now ⟨S, σ, History.pre h⟩).2 := by
  rw [now_eq_get, now_eq_get]
  convert State.apply_del_snd _
  · exact x
  · exact y
  · simp [State.after]

/-- After equivalent histories we have the same location. -/
theorem equiv_then_same_loc {S : State M} {σ h τ h'} :
    equiv ⟨σ,h⟩ ⟨τ,h'⟩ → (now ⟨S, σ, h⟩).2 = (now ⟨S, τ, h'⟩).2 := by
  revert τ h'
  induction σ generalizing S
  case nil => grind +suggestions
  case cons a' k hk =>
    intro τ h' h_equiv; rcases τ with ( _ | ⟨ a, τ ⟩ ) <;> simp_all only [History.isExecutable,
      now_nil]
    · grind +suggestions
    · unfold equiv at h_equiv
      rcases a' with ( _ | _ ) <;> rcases a with ( _ | _ ) <;> simp_all only [History.isExecutable]
      · rw [ now_cons_snd_move, now_cons_snd_move ]
      · rw [ now_cons_snd_del, now_cons_snd_del ]
        exact hk h_equiv.1

-- TODO equiv implies same type ?

/-! ## Semantics -/

/-- History-based Semantics -/
def HState.eval {M : @PreModel P} (H : @HState P M) (φ : @Form P) : Prop :=
  match H with
  | ⟨S₀, σ, h⟩ =>
    match φ with
    | .top => True
    | .atom p => M.V p H.loc = true
    | .neg φ => ¬ eval H φ
    | .conj φ₁ φ₂ => eval H φ₁ ∧ eval H φ₂
    | .mov φ => ∃ x y h', eval ⟨S₀, .move x y :: σ, h'⟩ φ
    | .del φ => ∃ x y h', eval ⟨S₀, .del  x y :: σ, h'⟩ φ
    | .K φ => ∀ vτ, equiv ⟨σ, h⟩ vτ → eval ⟨S₀, vτ.val, vτ.property⟩ φ

/-- Validity in the History-based Semantics -/
def Form.historyValid (φ : @Form P) : Prop := ∀ M, ∀ G : @HState P M, HState.eval G φ

instance instSemanticsHState {M : @PreModel P} : @Semantics P (@HState P M) := ⟨HState.eval⟩

theorem HState.eval_imp :
    HState.eval H (φ1 ⇒ φ2) ↔ (HState.eval H φ1 → HState.eval H φ2) := by
  simp [HState.eval, Form.imp]

theorem HState.eval_delBox (S₀ : @State P M) (σ : History) h :
    HState.eval ⟨S₀, σ, h⟩ (▪φ) ↔ ∀ x y h', HState.eval ⟨S₀, .del  x y :: σ, h'⟩ φ := by
  unfold Form.delBox
  grind [HState.eval]

theorem HState.eval_movBox (S₀ : @State P M) (σ : History) h :
    HState.eval ⟨S₀, σ, h⟩ (□φ) ↔ ∀ x y h', HState.eval ⟨S₀, .move  x y :: σ, h'⟩ φ := by
  unfold Form.movBox
  grind [HState.eval]

theorem HState.know_then_true {S₀ : @State P M} {σ : History} {h} {φ} :
    HState.eval ⟨S₀, σ, h⟩ (.K φ) → HState.eval ⟨S₀, σ, h⟩ φ := by
  intro know
  simp only [eval] at know
  exact know ⟨σ,h⟩ (equiv_refl ⟨σ, h⟩)

/-- Initial history state. -/
def State.toHState {M} (S₀ : @State P M) : @HState P M := ⟨S₀, [], by simp⟩

/-- Evaluate formulas at a `State` by converting it to an `HState`. -/
instance instSemanticsState {M : @PreModel P} : @Semantics P (@State P M) :=
  ⟨fun S₀ φ => S₀.toHState.eval φ⟩

/-! ## Decidability / Model Checking -/

instance HState.Decidable_see_eq {M : @PreModel P} {H1 H2 : @HState P M} :
    Decidable  (H1.see = H2.see) := by
  have := M.N_decEq
  apply decEq

open History in
/-- Computable version of `equiv`: given one history, return list of all equivalent ones. -/
def equiv_all {M : @PreModel P} {S₀ : State M} : S₀.ValidHist → Finset S₀.ValidHist
  | ⟨[], h⟩ => {⟨[], h⟩}
  | ⟨.move x y :: σ, h1⟩ =>
      (equiv_all ⟨σ, pre h1⟩).attach.biUnion (fun τ =>
        if h : History.isExecutable S₀ (Action.move x y :: τ.val.val)
        then
          if (HState.see ⟨S₀, .move x y :: σ, h1⟩ = HState.see ⟨S₀, .move x y :: τ.val.val, h⟩)
          then { ⟨.move x y :: τ.val.val, h⟩ }
          else ∅
        else ∅)
  | ⟨.del x y :: σ, h1⟩ =>
      (equiv_all ⟨σ, pre h1⟩).attach.biUnion (fun τ =>
        M.N_fin.elems.biUnion (fun x' =>
          M.N_fin.elems.biUnion (fun y' =>
            if h2 : History.isExecutable S₀ (Action.del x' y' :: τ.val.val)
            then
              if (HState.see ⟨S₀, .del x y :: σ, h1⟩ = HState.see ⟨S₀, .del x' y' :: τ.val.val, h2⟩)
              then { ⟨.del x' y' :: τ.val.val, h2⟩ }
              else ∅
            else ∅)))
termination_by
  σ => σ.1.length
decreasing_by
  · simp
  · simp

theorem equiv_all_spec {M : @PreModel P} {S₀ : State M} {σ τ : S₀.ValidHist} :
    equiv σ τ ↔ τ ∈ equiv_all σ := by
  rcases σ with ⟨σ, σ_isExec⟩
  rcases τ with ⟨τ, τ_isExec⟩
  cases σ <;> cases τ
  case nil.nil =>
    simp [equiv_all]
  case nil.cons =>
    simp [equiv_all]
  case cons.nil a rest =>
    cases a <;> simp [equiv, equiv_all] <;> grind
  case cons.cons m1 σ m2 τ =>
    cases m1 <;> cases m2
    case move.del => simp [equiv, equiv_all]; grind
    case del.move => simp [equiv, equiv_all]; grind
    case move.move =>
      simp only [equiv, equiv_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      have IH := @equiv_all_spec M S₀ ⟨σ, History.pre σ_isExec⟩ ⟨τ, History.pre τ_isExec⟩
      rw [IH]
      clear IH
      constructor
      · rintro ⟨τ_in, x_eq, y_eq, see_eq⟩; grind
      · rintro ⟨σ', σ'_in, bla⟩
        split at bla
        · split at bla
          · simp_all
            cases bla
            simp_all
          · grind
        · simp_all
    case del.del x1 y1 x2 y2 =>
      simp only [equiv, equiv_all, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      have IH := @equiv_all_spec M S₀ ⟨σ, History.pre σ_isExec⟩ ⟨τ, History.pre τ_isExec⟩
      rw [IH]
      clear IH
      constructor
      · rintro ⟨τ_in, see_eq⟩
        refine ⟨ ⟨τ, History.pre τ_isExec⟩, τ_in
               , x2, @Fintype.complete _ M.N_fin x2
               , y2, @Fintype.complete _ M.N_fin y2, ?_ ⟩
        split <;> try simp_all
      · rintro ⟨σ', σ'_in, x, x_in, y, y_in, bla⟩
        split at bla
        · split at bla
          · simp_all
            cases bla
            simp_all
          · grind
        · simp_all
termination_by
  σ.1.length

/-- This implements the model checker so we can evaluate examples. -/
instance HState.eval_dec {P M H} φ : Decidable (@HState.eval P M H φ) := by
  cases φ <;> simp_all only [eval]
  case top => exact instDecidableTrue
  case atom => apply Bool.decEq
  case neg φ =>
    have IH := @eval_dec P M H φ
    exact instDecidableNot
  case conj φ1 φ2 =>
    have IH1 := @eval_dec P M H φ1
    have IH2 := @eval_dec P M H φ2
    exact instDecidableAnd
  case mov φ =>
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro x
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro y
    by_cases History.isExecutable H.S₀ (Action.move x y :: H.σ)
    · simp_all only [exists_true_left]; apply eval_dec φ
    · apply isFalse; grind
  case del φ =>
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro x
    apply @Fintype.decidableExistsFintype _ _ ?_ M.N_fin
    intro y
    by_cases History.isExecutable H.S₀ (Action.del x y :: H.σ)
    · simp_all only [exists_true_left]; apply eval_dec φ
    · apply isFalse; grind
  case K φ =>
    have IH := fun H => @eval_dec P M H φ
    apply @decidable_of_iff _
      (∀ (vτ_equ : { vτ : H.S₀.ValidHist  // equiv ⟨H.σ, H.isExec⟩ vτ }),
        HState.eval ⟨H.S₀, vτ_equ.val.val, vτ_equ.val.prop⟩ φ) ?_ ?_
    · aesop
    · apply @Fintype.decidableForallFintype _ _ _ ?_
      apply Fintype.subtype _
      · have := @equiv_all_spec
        aesop

instance {M} {S : @State P M} {φ : Form} : Decidable (@Semantics.satisfies P _ _ S.toHState φ) :=
  @HState.eval_dec _ M ⟨S, [], by simp⟩ φ

instance {M} {S : @State P M} {φ : Form} : Decidable (@Semantics.satisfies P _ _ S φ) :=
  @HState.eval_dec _ M ⟨S, [], by simp⟩ φ
