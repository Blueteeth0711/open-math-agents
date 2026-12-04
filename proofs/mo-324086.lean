import OMAStatements.S_mo_324086

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_324086.main := by
  intro R _ a b c d e f g h
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩
