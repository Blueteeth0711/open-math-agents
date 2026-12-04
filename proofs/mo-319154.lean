import OMAStatements.S_mo_319154

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  set t := B / (C * A + 1) with ht_def
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have ht : 0 < t := by positivity
  have hlt : C * A * t < B := by
    rw [ht_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨Real.sqrt t, Real.sqrt_pos.2 ht, ?_⟩
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h4 : Real.sqrt t ^ 4 = t ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
  rw [h4, h2]
  nlinarith
