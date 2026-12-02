import OMAStatements.S_mo_105002

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_105002.main := by
  intro k _ _ n I; exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
