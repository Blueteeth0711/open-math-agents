import OMAStatements.S_mo_378574

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_378574.main := by
  intro s hs _; exact riemannZeta_ne_zero_of_one_le_re hs
