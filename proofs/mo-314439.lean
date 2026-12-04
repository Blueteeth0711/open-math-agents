import OMAStatements.S_mo_314439

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Set.mem_setOf_eq] at hx ⊢
    rw [lt_div_iff₀ hB] at hx
    linarith [(h p x).2, mul_comm (d p x) B]
  · simp only [Set.mem_setOf_eq] at hx ⊢
    rw [lt_div_iff₀ hA]
    linarith [(h p x).1, mul_comm (d p x) A]
