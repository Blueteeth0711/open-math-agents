import OMAStatements.S_mo_397320

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ h; exact h.card_edgeFinset
