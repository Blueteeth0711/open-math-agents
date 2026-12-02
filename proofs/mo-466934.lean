import OMAStatements.S_mo_466934

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by ring, ?_, ?_, ?_, ?_, Real.hasDerivAt_sin r⟩
  · have := (Real.hasDerivAt_cos s).const_mul (Real.cos r)
    exact this.congr_deriv (by ring)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · have := (Real.hasDerivAt_cos r).mul_const (Real.cos s)
    exact this.congr_deriv (by ring)
  · have := (Real.hasDerivAt_cos r).mul_const (Real.sin s)
    exact this.congr_deriv (by ring)
