import OMAStatements.S_mo_215584

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro n K hK hc; exact closure_convexHull_extremePoints hK hc
