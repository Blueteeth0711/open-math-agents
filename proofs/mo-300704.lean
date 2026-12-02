import OMAStatements.S_mo_300704

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.ext_iff.mp h).1⟩
  constructor
  · intro h; have := (Prod.ext_iff.mp h).2; simp at this; exact this.symm
  · rintro rfl; simp
