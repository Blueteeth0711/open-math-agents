import OMAStatements.S_mo_513908

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  simpa using hT.apply_eigenvectorBasis hn i
