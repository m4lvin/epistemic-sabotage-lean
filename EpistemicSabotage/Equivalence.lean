module

public import Lean.LibrarySuggestions.Default

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.DepRewrite

public import EpistemicSabotage.HistoryBased
public import EpistemicSabotage.GraphBased

@[expose] public section

-- The set of atomic propositions.
variable {P : Type}

-- TODO def GState.to_HState
-- Not definable in general, need GState.isReachable
-- Then probably still tricky to actually compute.

/-- Convert a history state to a graph state. -/
def HState.to_GState {M : @PreModel P} (H : HState M) : GState M :=
  ⟨ now H
  , have := M.N_decEq
    (equiv_all H.2).image (fun τ => (now ⟨H.1,τ.1,τ.2⟩).1)
  , by simp only [Finset.mem_image]; refine ⟨H.2, by simp [← equiv_all_spec], by simp⟩ ⟩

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

/-- Resulting κ afterV a `Action.move` step. An instance of `GState.apply_move_κ`. -/
theorem afterV_move_rels {M} {S : @State P M} {σ' : History} {x y : M.N} inc
    (hσ : History.isExecutable S (.move x y :: σ'))
    : let S' : State M := (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.move x y :: σ', hσ⟩).1
      have := M.N_decEq
      (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.move x y :: σ', hσ⟩).κ
    = (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ', History.pre hσ⟩).κ.filter
        (fun E' => see S' = see ⟨E', S'.2⟩) :=
  GState.apply_move_κ (afterV_apply_eq_afterV_cons hσ)

/-- Resulting κ afterV a `Action.del` step. An instance of `GState.apply_del_κ`. -/
theorem afterV_del_rels {M} {S : @State P M} {σ' : History} {x y : M.N} inc
    (hσ : History.isExecutable S (.del x y :: σ'))
    : have := M.N_decEq
      (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.del x y :: σ', hσ⟩).κ
    = ((GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ', History.pre hσ⟩).κ.biUnion
        (fun R => R.image (fun x'y' => R.erase x'y'))).filter
        (fun E' => see (GState.afterV ⟨S, {S.1}, inc⟩ ⟨.del x y :: σ', hσ⟩).S
                 = see ⟨E', (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ', History.pre hσ⟩).S.2⟩) :=
  GState.apply_del_κ (afterV_apply_eq_afterV_cons hσ)

theorem see_eq_HState_see {M : @PreModel P} (S : State M) (σ : @History M.N)
    (h : History.isExecutable S σ = true) :
    see (now ⟨S, σ, h⟩) = HState.see ⟨S, σ, h⟩ := by
  unfold see HState.see HState.loc
  simp only [Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false]
  rcases (now ⟨S, σ, h⟩) with ⟨E, s⟩
  ext ⟨a, b⟩; simp [List.mem_cons]

theorem now_cons_fst_move {M : @PreModel P} {S : State M} {x y : M.N}
    {σ : @History M.N} {h : History.isExecutable S (.move x y :: σ) = true} :
    (now ⟨S, .move x y :: σ, h⟩).1 = (now ⟨S, σ, History.pre h⟩).1 := by
  have h1 := @now_eq_after _ M S (.move x y :: σ) h
  have h2 := @now_eq_after _ M S σ (History.pre h)
  simp only [State.after, Option.bind_eq_bind] at h1; rw [← h2] at h1; simp [Option.bind] at h1
  rcases hnow : (now ⟨S, σ, History.pre h⟩) with ⟨E, s⟩
  have := M.N_decEq; grind [State.apply]

theorem now_cons_fst_del {M : @PreModel P} {S : State M} {x y : M.N}
    {σ : @History M.N} {h : History.isExecutable S (.del x y :: σ) = true} :
    have := M.N_decEq
    (now ⟨S, .del x y :: σ, h⟩).1 = (now ⟨S, σ, History.pre h⟩).1.erase (x, y) := by
  have h1 := @now_eq_after _ M S (.del x y :: σ) h
  have h2 := @now_eq_after _ M S σ (History.pre h)
  simp only [State.after, Option.bind_eq_bind] at h1; rw [← h2] at h1; simp [Option.bind] at h1
  rcases hnow : (now ⟨S, σ, History.pre h⟩) with ⟨E, s⟩
  have := M.N_decEq; grind [State.apply]

/-
Lemma "equivalent_history_only_if_same_k"
After equivalent histories we have the same κ.
-/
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
      cases a <;> cases b <;> simp only [equiv] at equ
      case move.move x y x y =>
        rcases equ with ⟨equ', same_x, same_y, same_see⟩
        subst_eqs
        specialize IH equ'
        rw [afterV_move_rels inc hσ, afterV_move_rels inc hτ]
        rw [IH]
        ext R
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro R_in
        grind +suggestions
      case del.del =>
      · rcases equ with ⟨equ', same_see⟩
        specialize IH equ'
        grind +suggestions

/-- Lemma "k_modifier".
For every reachable graph state witnessed by (S₀,σ) and
for any relation in the κ set the agent then considers possible,
there is an equivalent history leading to the same relation. -/
theorem epistemic_witness {M : @PreModel P} {G : GState M} S₀ (σ : S₀.ValidHist) :
    GState.afterV ⟨S₀, {S₀.1}, by simp⟩ σ = G →
      ∀ r ∈ G.κ, ∃ (τ : S₀.ValidHist), (now ⟨S₀, τ.1, τ.2⟩).1 = r ∧ equiv σ τ := by
  rcases σ with ⟨σ, h⟩
  induction σ generalizing G
  case nil => intro def_G R R_in; simp_all; grind
  case cons a rest IH =>
    intro def_G R R_in
    subst def_G
    cases a
    case move x y =>
      simp only [afterV_move_rels, Finset.mem_filter] at R_in
      rcases R_in with ⟨R_in_rest, h_see⟩
      -- By IH, ∃ τ₀ equiv to rest with (now τ₀).1 = R
      specialize IH (History.pre h) rfl R R_in_rest
      rcases IH with ⟨τ₀, h_now_eq, h_equiv⟩
      -- Need to show the move is executable from (now τ₀)
      have h_loc : (now ⟨S₀, τ₀.1, τ₀.2⟩).2 = (now ⟨S₀, rest, History.pre h⟩).2 :=
        equiv_then_same_loc (equiv_symm h_equiv)
      have h_x_eq : x = (now ⟨S₀, rest, History.pre h⟩).2 := by
        -- Since the move action is executable, we have x = (now rest).2.
        have h_move_exec : (S₀.after (Action.move x y :: rest)).isSome :=
          Eq.symm (Bool.le_antisymm (fun a => h) (congrFun rfl))
        obtain ⟨ S₁, hS₁ ⟩ := Option.isSome_iff_exists.mp h_move_exec;
        have h_move_exec : S₁ = (S₀.after rest).bind (fun S₂ => S₂.apply (Action.move x y)) :=
          hS₁.symm
        rcases h : S₀.after rest with _ | ⟨val⟩ <;> simp_all [ State.apply ]
        cases val; simp_all [now]; aesop
      have h_xy_in_R : (x, y) ∈ R := by
        have h_xy_in_now : (x, y) ∈ (now ⟨S₀, .move x y :: rest, h⟩).1 := by
          have after_eq : (S₀.after (Action.move x y :: rest))
                        = some (now ⟨S₀, Action.move x y :: rest, h⟩) := Eq.symm now_eq_after
          rw [State.after] at after_eq
          simp only [Option.bind_eq_bind] at *
          rw [Option.bind_eq_some_iff] at after_eq
          obtain ⟨a, ha₁, ha₂⟩ := after_eq
          unfold State.apply at ha₂
          grind
        have h_xy_in_see_now : (x, y) ∈ see (now ⟨S₀, .move x y :: rest, h⟩) := by
          have h_xy_in_R : (now ⟨S₀, .move x y :: rest, h⟩).2 = y := now_cons_snd_move
          unfold see; aesop
        have : (x, y) ∈ see (R, (⟨S₀, {S₀.1}, by simp⟩⌈⟨.move x y :: rest, h⟩⌉).S.2) := by grind
        unfold see at this; simp_all
      have h_exec : History.isExecutable S₀ (.move x y :: τ₀.1) := by
        rw [History.isExectuable_cons] at h
        have h_apply : (S₀.after τ₀.val).get τ₀.2 = now ⟨S₀, τ₀.1, τ₀.2⟩ := Eq.symm now_eq_get
        generalize_proofs at *
        have h_apply : (S₀.after τ₀.val).get τ₀.2 = ⟨R, (now ⟨S₀, rest, h.1⟩).2⟩ :=
          h_apply.trans (Prod.ext h_now_eq h_loc)
        rw [History.isExectuable_cons]
        grind [State.apply]
      refine ⟨⟨.move x y :: τ₀.1, h_exec⟩, ?_, ?_⟩
      · rw [now_cons_fst_move]; exact h_now_eq
      · simp only [equiv, Subtype.coe_eta, true_and, h_equiv]
        rw [afterV_S_eq_now, now_cons_snd_move, see_eq_HState_see] at h_see
        rw [h_see]
        simp only [HState.see, List.mem_cons, List.not_mem_nil, or_false]
        rw [now_cons_fst_move]
        simp only [HState.loc, Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false,
          h_now_eq]
        rw [now_cons_snd_move]
        unfold see
        aesop
    case del x y =>
      rw [afterV_del_rels] at R_in
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Prod.exists] at R_in
      obtain ⟨⟨R₀, R₀_in, x', y', hR⟩, h_see⟩ := R_in
      obtain ⟨hxy'_mem, hR_eq⟩ := hR
      obtain ⟨τ₀, h_now_eq, h_equiv⟩ := IH (History.pre h) rfl R₀ R₀_in
      have h_exec : History.isExecutable S₀ (.del x' y' :: τ₀.1) = true := by
        simp_all only [History.isExecutable]
        have h_exec : (S₀.after τ₀.val).isSome = true := τ₀.2
        have h_exec : (S₀.after (Action.del x' y' :: τ₀.val))
                    = (S₀.after τ₀.val) >>= fun S => S.apply (Action.del x' y') := by
          simp [State.after]
        rcases h : S₀.after τ₀.val with _|⟨S⟩ <;> simp_all
        -- Since (x', y') is in R₀, which is the first component of S, del should be executable.
        have h_del_exec : (x', y') ∈ S.1 := by rcases τ₀ with ⟨τ₀,h_τ₀⟩; grind
        cases S; simp_all [State.apply]
      refine ⟨⟨.del x' y' :: τ₀.1, h_exec⟩, ?_, ?_⟩
      · rw [now_cons_fst_del, h_now_eq, hR_eq]
      · simp only [equiv]
        refine ⟨h_equiv, ?_⟩
        convert h_see using 1
        · apply Eq.symm; convert see_eq_HState_see _ _ _ using 1; rw [afterV_S_eq_now]
        · simp only [HState.see, List.mem_cons, List.not_mem_nil, or_false, see]
          simp only [HState.loc, Function.comp_apply, now_cons_snd_del, List.mem_cons,
            List.not_mem_nil, or_false, now_cons_fst_del]
          rw [ now_cons_snd_del, h_now_eq ]
          congr! 2
          simp only [List.mem_cons, List.not_mem_nil, or_false, afterV_S_eq_now]
          rw [equiv_then_same_loc h_equiv]

/-- Lemma "hist_iff_reach_graph" -/
theorem agreement {M : @PreModel P} {S} {σ : @History M.N} {h} {inc : S.1 ∈ {S.1}} {φ} :
    GState.eval (GState.afterV ⟨S, {S.1}, inc⟩ ⟨σ, h⟩) φ
    ↔
    HState.eval ⟨S, σ, h⟩ φ := by
  induction φ generalizing σ h inc
  case top => simp [GState.eval, HState.eval]
  case atom =>
    simp [GState.eval, HState.eval]
    simp [reach_same_loc, HState.loc]
  case neg =>
    simp_all [GState.eval, HState.eval]
  case conj =>
    simp_all [GState.eval, HState.eval]
  case mov φ IH =>
    simp_all only [forall_true_left, GState.eval, HState.eval]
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
    simp_all only [forall_true_left, GState.eval, HState.eval]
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
    simp only [HState.eval]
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
      simp_all only [Finset.mem_attach, Subtype.coe_eta]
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
