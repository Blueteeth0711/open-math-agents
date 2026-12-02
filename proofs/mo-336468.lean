import OMAStatements.S_mo_336468

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_336468.main := by
  intro K _ W _ C; exact WeierstrassCurve.variableChange_j ..
