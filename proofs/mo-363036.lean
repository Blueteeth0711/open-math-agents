import OMAStatements.S_mo_363036

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  let S : Set ℝ := {0, 1}
  have hS : ∀ x ∈ S, 1 - x ∈ S := by
    intro x hx; rcases hx with rfl | rfl <;> simp [S]
  refine ⟨S, inferInstance, ⟨⟨0, by simp [S]⟩⟩, ?_, fun x => ⟨1 - x.1, hS x.1 x.2⟩, ?_, ?_⟩
  · rw [← isCompact_iff_isCompact_univ]; exact (Set.toFinite S).isCompact
  · fun_prop
  · rintro ⟨x, hx⟩ h
    have := congrArg Subtype.val h
    simp only at this
    rcases hx with rfl | rfl <;> norm_num at this
