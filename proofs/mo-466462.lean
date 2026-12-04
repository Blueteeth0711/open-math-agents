import OMAStatements.S_mo_466462

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  intro n
  exact primorial_le_four_pow n
