import EpistemicSabotage.HistoryBased

theorem no_forgetting {P} {φ : @Form P} :
    Form.historyValid (𝕂 ▪ φ ⇒ ▪ 𝕂 φ) := by
  intro M H
  rw [HState.eval_imp]
  intro knows_box -- lhs
  rw [HState.eval_delBox]
  intro x y h' -- Suppose any deletion xy happens after `H.σ`.
  simp [HState.eval]
  -- Now let τ' be some sequence considered possible after del xy:
  intro τ' xy_equiv_τ'
  rw [equiv_all_spec] at xy_equiv_τ'
  simp [equiv_all] at *
  -- By def of ~ there exist `x2`, `xy` and `τ` such that `τ' = (del x2 y2 :: τ)`.
  rcases xy_equiv_τ' with ⟨τ, τ_in, x2, x2_in, y2, y2_in, h2, see_eq, τ'_def⟩
  -- Now we apply the left hand side to `τ` ...
  simp [HState.eval, equiv_all_spec] at knows_box
  specialize knows_box τ τ_in
  rw [HState.eval_delBox] at knows_box
  -- ... and to `del x2 xy`:
  specialize knows_box x2 y2 h2
  rw [τ'_def]
  exact knows_box
