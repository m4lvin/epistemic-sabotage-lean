module

public import EpistemicSabotage.HistoryBased

@[expose] public section

theorem no_forgetting_del {P} {φ : @Form P} :
    Form.historyValid (𝕂 ▪ φ ⇒ ▪ 𝕂 φ) := by
  intro M H
  rw [HState.eval_imp]
  intro knows_box -- lhs
  rcases H with ⟨S₀,⟨σ,h⟩⟩
  rw [HState.eval_delBox]
  intro x y h' -- Suppose any deletion xy happens after `H.σ`.
  simp only [HState.eval]
  -- Now let τ' be some sequence considered possible after del xy:
  intro τ' xy_equiv_τ'
  rw [equiv_all_spec] at xy_equiv_τ'
  simp only [equiv_all, Finset.mem_biUnion] at xy_equiv_τ'
  -- By def of ~ there exist `x2`, `xy` and `τ` such that `τ' = (del x2 y2 :: τ)`.
  rcases xy_equiv_τ' with ⟨τ, τ_in, x2, x2_in, y2, y2_in, τ'_in⟩
  -- Now we apply the left hand side to `τ` ...
  simp only [HState.eval, equiv_all_spec] at knows_box
  specialize knows_box τ τ_in
  rw [HState.eval_delBox] at knows_box
  -- ... and to `del x2 xy`:
  specialize knows_box x2 y2
  grind

theorem no_forgetting_move {P} {φ : @Form P} :
    Form.historyValid (𝕂 □ φ ⇒ □ 𝕂 φ) := by
  intro M H
  rw [HState.eval_imp]
  intro knows_box -- lhs
  rcases H with ⟨S₀,⟨σ,h⟩⟩
  rw [HState.eval_movBox]
  intro x y h' -- Suppose any move xy happens after `H.σ`.
  simp only [HState.eval]
  -- Now let τ' be some sequence considered possible after the move:
  intro τ' xy_equiv_τ'
  rw [equiv_all_spec] at xy_equiv_τ'
  simp only [equiv_all, Finset.mem_biUnion] at xy_equiv_τ'
  -- By def of ~ there exist `x2`, `xy` and `τ` such that `τ' = (del x2 y2 :: τ)`.
  rcases xy_equiv_τ' with ⟨τ, τ_in, τ'_in⟩
  split at τ'_in; case isFalse => simp at τ'_in
  split at τ'_in; case isFalse => simp at τ'_in
  simp at τ'_in
  -- Now we apply the left hand side to `τ` ...
  simp only [HState.eval, equiv_all_spec] at knows_box
  specialize knows_box τ τ_in
  rw [HState.eval_movBox] at knows_box
  -- ... and to `mov x y`:
  specialize knows_box x y
  grind
