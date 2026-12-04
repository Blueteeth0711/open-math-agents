import OMAStatements.S_mo_279679

-- Credit: @Blueteeth0711

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  refine le_min ?_ ?_
  · calc ⟪x, g⟫_ℝ ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg g)
  · have h1 : ⟪x - c, g⟫_ℝ ≤ s * ‖g‖ :=
      (real_inner_le_norm _ g).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg g))
    rw [inner_sub_left] at h1
    linarith
