import OMAStatements.S_mo_280607

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (1 : ℚ)) h
  have h2 := congrArg (Polynomial.eval (-1 : ℚ)) h
  simp at h1 h2
  rw [h1] at h2
  norm_num at h2
