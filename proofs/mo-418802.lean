import OMAStatements.S_mo_418802

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F h; exact Ultrafilter.exists_le F
