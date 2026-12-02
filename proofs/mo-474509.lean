import OMAStatements.S_mo_474509

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
