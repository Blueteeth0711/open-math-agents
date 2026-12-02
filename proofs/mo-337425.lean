import OMAStatements.S_mo_337425

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  refine ⟨?_, ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp; ring
  · have := Real.pi_gt_three; nlinarith
