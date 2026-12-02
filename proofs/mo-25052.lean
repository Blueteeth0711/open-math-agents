import OMAStatements.S_mo_25052

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := by
  intro n s; exact convexHull_eq_union
