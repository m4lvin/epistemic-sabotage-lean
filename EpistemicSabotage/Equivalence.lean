import EpistemicSabotage.HistoryBased
import EpistemicSabotage.GraphBased

-- The set of atomic propositions.
variable {P : Type}

-- TODO def GState.to_HState
-- Not definable in general, need GState.isReachable
-- Then probably still tricky to actually compute.

def HState.to_GState (H : HState M) : GState M :=
  ⟨ now H
  , (equiv_all ⟨H.2,H.3⟩).map (fun τ => (now ⟨H.1,τ.1,τ.2⟩).1)
  , by simp; refine ⟨⟨H.2,H.3⟩, by simp [← equiv_all_spec], by simp⟩ ⟩

theorem reach_same_loc :
    (GState.afterV ⟨S, [S.1], inc⟩ ⟨σ, h⟩).1.2 = (now ⟨S,σ,h⟩).2 := by
  induction σ
  · simp
  case cons =>
    -- easy but needs case distinction if move happens?
    sorry

/-- Lemma 30: For every reachable graph state witnessed by (S₀,σ) and
for any relation in the κ set the agent then considers possible, there
must exist an equivalent history leading to the same relation. -/
theorem epistemic_witness {M : @PreModel P} {G : GState M} :
  G.isReachable →
    ∀ S₀ (σ : S₀.ValidHist), now ⟨S₀, σ.1, σ.2⟩ = G.S →
      ∀ r ∈ G.R, ∃ (τ : S₀.ValidHist), (now ⟨S₀, τ.1, τ.2⟩).1 = r -- List equality maybe too strong?
                                        ∧ equiv σ τ := by
  intro reachG S₀ σ now_def
  sorry

/-- Lemma 31 -/
theorem agreement {M : @PreModel P} {S} {σ : @History M.N} {h} {inc : S.1 ∈ [S.1]} {φ} :
    GState.eval (GState.afterV ⟨S, [S.1], inc⟩ ⟨σ, h⟩) φ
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
    · rintro ⟨x, y, G', def_G', G'_phi⟩
      refine ⟨x, y, ?_⟩
      have isEx : History.isExectuable S (Action.move x y :: σ) = true := by
        simp [History.isExectuable]
        have := @GState.after_isSome_iff_State_after_isSome P M -- useful?
        sorry
      specialize @IH (.move x y :: σ) isEx trivial
      refine ⟨isEx,?_⟩
      · rw [← IH]
        have : GState.afterV ⟨S, [S.1], by simp⟩ ⟨Action.move x y :: σ, by grind⟩ = G' := by
          unfold GState.afterV
          sorry
        rw [this]
        exact G'_phi
    -- History to Graph:
    ·
      sorry
  case del φ IH =>
    sorry
  case K φ IH =>
    -- use Lemma 30 here?
    have := @epistemic_witness P M
    sorry

/-- The two semantics have the same validities on reachable graphs. -/
theorem same_validity : ∀ φ : @Form P, φ.historyValid ↔ φ.graphReachableValid := by
  intro φ
  constructor
  · intro hval
    intro M G reachG
    rcases reachG with ⟨S, σ, def_G⟩
    have h : History.isExectuable S σ := by
      have := @GState.after_some_then_State_after_some P M σ _ _ def_G
      unfold History.isExectuable
      grind
    specialize hval M ⟨S, σ, h⟩
    have := @agreement _ M S σ h (by simp) φ
    rw [← this] at hval
    rw [← GState.afterV_def_of_eq_some def_G h]
    exact hval
  · intro gval
    intro M H
    rcases H with ⟨S0, σ, h⟩
    specialize gval M
    have := @agreement _ M S0 σ h (by simp) φ
    apply this.mp
    apply gval
    apply GSTate.afterV_isReachable
