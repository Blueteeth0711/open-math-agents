import OMAStatements.S_mo_323072

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_323072.main := by
  intro K _ _ h; exact NumberField.abs_discr_ge h
