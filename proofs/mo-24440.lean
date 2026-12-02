import OMAStatements.S_mo_24440

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_24440.main := by
  intro E _ _ _ n T hT hn
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, hT.apply_eigenvectorBasis hn⟩
