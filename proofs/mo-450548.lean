import OMAStatements.S_mo_450548

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r hr0 hr1
  refine ⟨Real.exp_zero, fun t => Real.hasDerivAt_exp t, fun t ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos t)]
  linarith [Real.one_le_exp ht]
