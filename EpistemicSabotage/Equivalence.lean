import Mathlib.Tactic.Convert
import Mathlib.Tactic.DepRewrite

import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

-- The set of atomic propositions.
variable {P : Type}

-- TODO def GState.to_HState
-- Not definable in general, need GState.isReachable
-- Then probably still tricky to actually compute.

-- WIP: Trying to get nicer notation.

-- notation S "⋯" => State.toGState S

@[app_unexpander GState.mk]
def unexpandGStateMk : Lean.PrettyPrinter.Unexpander
  | `($_ $S $κ $inc) => `(⟨$S, $κ, $inc⟩)
  | _ => throw ()

notation G "⌈" σ "⌉" => GState.afterV G σ

@[app_unexpander GState.afterV]
def unexpandGStateAfterV : Lean.PrettyPrinter.Unexpander
  | `($_ $G $σ) => `($G⌈$σ⌉)
  | _ => throw ()

/-- Convert a history state to a graph state. -/
def HState.to_GState {M : @PreModel P} (H : HState M) : GState M :=
  ⟨ now H
  , have := M.N_decEq
    (equiv_all ⟨H.2,H.3⟩).image (fun τ => (now ⟨H.1,τ.1,τ.2⟩).1)
  , by simp; refine ⟨⟨H.2,H.3⟩, by simp [← equiv_all_spec], by simp⟩ ⟩

theorem reach_same_loc {M : @PreModel P} {S : State M} inc {σ h} :
    (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ, h⟩).1.2 = (now ⟨S,σ,h⟩).2 := by
  induction σ
  · simp
  case cons a rest IH =>
    specialize @IH (History.pre h)
    grind

@[grind .]
theorem afterV_S_eq_now S₀ h inc :
    (GState.afterV ⟨S₀, {S₀.1}, inc⟩ ⟨σ, h⟩).S = now ⟨S₀, σ, h⟩ := by
  grind

/-- AfterV equivalent histories we have the same location. -/
theorem equiv_then_afterV_same_loc {S : State M} {inc} {σ τ : S.ValidHist} :
    equiv σ τ →   (GState.afterV ⟨S, {S.1}, inc⟩ σ).S.2
                = (GState.afterV ⟨S, {S.1}, inc⟩ τ).S.2 := by
  intro equ
  rcases σ with ⟨σ,h⟩
  rcases τ with ⟨τ,h'⟩
  rw [afterV_S_eq_now]
  rw [afterV_S_eq_now]
  apply equiv_then_same_loc equ

-- move ?
theorem afterV_move_eq_get isExec :
      (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.move x y :: σ', hσ⟩)
    = (((GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ', History.pre hσ⟩).apply (.move x y)).get isExec) := by
  unfold GState.afterV
  grind

/-- Resulting κ after a `Action.move` step. -/
theorem afterV_move_rels {M} {S : @State P M} {σ' : History} {x y : M.N} inc
    (hσ : History.isExecutable S (.move x y :: σ'))
    : let S' : State M := (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.move x y :: σ', hσ⟩).1
      have := M.N_decEq
      (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.move x y :: σ', hσ⟩).κ
    = (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ', History.pre hσ⟩).κ.filter
        (fun E' => see S' = see ⟨E', S'.2⟩) := by
  simp -- unfolding S'
  rw [afterV_move_eq_get ?_]
  · sorry
  · simp [History.isExecutable, State.after] at hσ
    rw [← GState.apply_isSome_iff_State_apply]
    grind

-- TODO
-- /-- Resulting κ after a `Action.del` step. -/
-- theorem afterV_del_rels

/-- Lemma "equivalent_history_only_if_same_k"
After equivalent histories we have the same κ. -/
theorem equiv_then_same_rels {M : @PreModel P} {S : State M} {inc} {σ τ : S.ValidHist} :
    equiv σ τ →   (GState.afterV ⟨S, {S.1}, inc⟩ σ).κ
                = (GState.afterV ⟨S, {S.1}, inc⟩ τ).κ := by
  intro equ
  rcases σ with ⟨σ,hσ⟩
  rcases τ with ⟨τ,hτ⟩
  induction σ generalizing τ hτ
  · simp_all
  case cons a σ' IH =>
    cases τ
    · exfalso; simp [equiv] at equ
    case cons b τ' =>
      specialize IH (History.pre hσ) τ' (History.pre hτ)
      cases a <;> cases b <;> simp [equiv] at equ
      case move.move x y x y =>
        rcases equ with ⟨equ', same_x, same_y, same_see⟩
        subst_eqs
        specialize IH equ'
        rw [afterV_move_rels inc hσ, afterV_move_rels inc hτ]
        rw [IH]
        ext R -- now with Finset, is this doable?
        simp
        intro R_in
        -- Lemma idea: equiv_then_see_same ???
        sorry
      case del.del =>
      · rcases equ with ⟨equ', same_see⟩
        specialize IH equ'
        -- need `afterV_del_rels` lemma first
        sorry

/-- Lemma "k_modifier".
For every reachable graph state witnessed by (S₀,σ) and
for any relation in the κ set the agent then considers possible,
there is an equivalent history leading to the same relation. -/
theorem epistemic_witness {M : @PreModel P} {G : GState M} S₀ (σ : S₀.ValidHist) :
    GState.afterV ⟨S₀, {S₀.1}, by simp⟩ σ = G →
      ∀ r ∈ G.κ, ∃ (τ : S₀.ValidHist), (now ⟨S₀, τ.1, τ.2⟩).1 = r
                                        ∧ equiv σ τ := by
  intro def_G R R_in
  rcases σ with ⟨σ, h⟩
  induction σ
  · simp_all
    rcases G with ⟨S, κ, inc⟩
    subst_eqs
    simp_all
  case cons a rest IH =>
    sorry

/-- Lemma "hist_iff_reach_graph" -/
theorem agreement {M : @PreModel P} {S} {σ : @History M.N} {h} {inc : S.1 ∈ {S.1}} {φ} :
    GState.eval (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ, h⟩) φ
    ↔
    HState.eval ⟨S, σ, h⟩ φ := by
  induction φ generalizing σ h inc
  · simp [GState.eval, HState.eval]
    simp [reach_same_loc, HState.loc]
  · simp_all [GState.eval, HState.eval]
  · simp_all [GState.eval, HState.eval]
  case mov φ IH =>
    simp_all [GState.eval, HState.eval]
    constructor
    -- Graph to History:
    · rintro ⟨x, y, G', def_G', G'_φ⟩
      have isEx : History.isExecutable S (.move x y :: σ) = true := by
        rw [History.isExectuable_cons, @Option.isSome_iff_exists]
        have := @GState.apply_some_then_State_apply_some P M (.move x y) _ _ def_G'
        simp_all only [Option.bind_eq_bind, true_and]
        grind [@Option.bind_eq_some_iff]
      specialize @IH (.move x y :: σ) isEx
      refine ⟨x, y, isEx, ?_⟩
      have : GState.afterV ⟨S, {S.1}, by simp⟩ ⟨.move x y :: σ, by grind⟩ = G' := by grind
      rw [← IH, this]
      exact G'_φ
    -- History to Graph:
    · rintro ⟨x, y, h', _φ⟩
      refine ⟨x, y, ?_⟩
      specialize @IH (.move x y :: σ) h'
      refine ⟨GState.afterV ⟨S, {S.1}, inc⟩ ⟨_, h'⟩, ?_, ?_⟩ <;> grind
  case del φ IH => -- COPY PASTA from `move` case
    simp_all [GState.eval, HState.eval]
    constructor
    -- Graph to History:
    · rintro ⟨x, y, G', def_G', G'_φ⟩
      have isEx : History.isExecutable S (.del x y :: σ) = true := by
        rw [History.isExectuable_cons, @Option.isSome_iff_exists]
        simp_all only [Option.bind_eq_bind, true_and]
        have := @GState.apply_some_then_State_apply_some P M (.del x y) _ _ def_G'
        grind [@Option.bind_eq_some_iff]
      specialize @IH (.del x y :: σ) isEx
      refine ⟨x, y, isEx, ?_⟩
      have : GState.afterV ⟨S, {S.1}, by simp⟩ ⟨.del x y :: σ, by grind⟩ = G' := by grind
      rw [← IH, this]
      exact G'_φ
    -- History to Graph:
    · rintro ⟨x, y, h', _φ⟩
      refine ⟨x, y, ?_⟩
      specialize @IH (.del x y :: σ) h'
      refine ⟨GState.afterV ⟨S, {S.1}, inc⟩ ⟨_, h'⟩, ?_, ?_⟩ <;> grind
  case K φ IH =>
    simp [HState.eval]
    constructor <;> intro hyp
    -- Given equivalent History, show it from Graph:
    · intro τ σ_equ_τ
      have by_lemma := @equiv_then_same_rels _ _ _ inc _ _ σ_equ_τ
      specialize @IH τ.1 τ.2 (by simp)
      rw [← IH]
      unfold GState.eval at hyp
      specialize hyp ⟨(GState.afterV ⟨S, {S.1}, inc⟩ ⟨τ.1, τ.2⟩).S.1, ?_⟩ (by simp)
      · rw [by_lemma]; exact (GState.afterV ⟨S, {S.1}, inc⟩ τ).inc
      convert hyp using 2
      · -- same S (by choice and because σ and τ reach same location)
        rw [equiv_then_afterV_same_loc σ_equ_τ]; rfl
      · -- same κ
        rw [by_lemma]; rfl
    -- Given some Graph, show it from History:
    · unfold GState.eval
      intro R R_in -- Take any relation considered possible
      -- Now apply the lemma ...
      have by_lemma := @epistemic_witness P M
        (GState.afterV ⟨S, {S.fst}, inc⟩ ⟨σ, h⟩) S
        ⟨σ,h⟩ (by grind) R
        (by simp)
      rcases by_lemma with ⟨τ, def_r, σ_equ_τ⟩ -- ... to get a τ ...
      specialize hyp τ σ_equ_τ -- ... to which we can apply the assumption ...
      rw [← @IH _ _ (by simp)] at hyp -- ... and the `IH`, so hyp now says GState.eval
      clear IH
      simp_all
      rw! [← def_r] -- needs dependent rewrite, otherwise motive not type correct
      convert hyp using 2
      · rw [equiv_then_afterV_same_loc σ_equ_τ]
        rcases τ with ⟨τ,h'⟩
        rw [@afterV_S_eq_now]
        rfl
      · apply @equiv_then_same_rels P M S inc ⟨σ,h⟩ τ σ_equ_τ

/-- The two semantics have the same validities on reachable graphs. -/
theorem same_validity : ∀ φ : @Form P, φ.historyValid ↔ φ.graphReachableValid := by
  intro φ
  constructor
  · intro hval M G reachG
    rcases reachG with ⟨S, σ, def_G⟩
    have h : History.isExecutable S σ := by
      have := @GState.after_some_then_State_after_some P M σ _ _ def_G
      unfold History.isExecutable
      grind
    specialize hval M ⟨S, σ, h⟩
    have := @agreement _ M S σ h (by simp) φ
    rw [← this] at hval
    rw [← GState.afterV_def_of_eq_some def_G h]
    exact hval
  · intro gval M H
    rcases H with ⟨S0, σ, h⟩
    specialize gval M
    have := @agreement _ M S0 σ h (by simp) φ
    apply this.mp
    apply gval
    apply GSTate.afterV_isReachable
