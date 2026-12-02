import OMAStatements.S_mo_450922

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  intro n; exact catalan_eq_centralBinom_div n
