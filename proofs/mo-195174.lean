import OMAStatements.S_mo_195174

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  intro ξ h; exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational h
