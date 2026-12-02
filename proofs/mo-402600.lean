import OMAStatements.S_mo_402600

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb; exact jacobiSym.quadratic_reciprocity ha hb
