import OMAStatements.S_mo_217754

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have := (Finset.card_le_card_shatterer F).trans (Finset.card_shatterer_le_sum_vcDim (𝒜 := F))
  simpa using this
