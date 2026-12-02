import OMAStatements.S_mo_224874

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  intro m n; exact Nat.gcd_rec m n
