import OMAStatements.S_mo_191668

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hl hr hna
  refine ⟨Isometry.of_dist_eq fun x y => ?_, ?_⟩
  · have e1 := hl x x⁻¹ y⁻¹
    have e2 := hr 1 (x * y⁻¹) y
    simp only [mul_inv_cancel, one_mul, inv_mul_cancel_right] at e1 e2
    rw [← e1, ← e2, dist_comm]
  · rintro ⟨a, b, hab⟩
    have h1 := hab 1
    simp only [inv_one, mul_one] at h1
    have hb : b = a⁻¹ := (inv_eq_of_mul_eq_one_right h1.symm).symm
    subst hb
    obtain ⟨x, y, hxy⟩ := hna
    apply hxy
    have h := hab (x * y)
    rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by simp [mul_assoc], ← hab x, ← hab y,
      mul_inv_rev] at h
    have := congrArg (·⁻¹) h
    simp only [mul_inv_rev, inv_inv] at this
    exact this
