import OMAStatements.S_mo_190770
import Mathlib

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have hsign : ∀ g h : Equiv.Perm (Fin 3), Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
    intro g h
    simp only [map_mul, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign h)]
    group
  have hcube : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ^ 3 = 1 := by decide
  refine ⟨fun g h hord => ?_, fun σ => ⟨?_, ?_⟩⟩
  · have h3 := orderOf_dvd_of_pow_eq_one (hcube _ (hsign g h))
    rw [hord] at h3; norm_num at h3
  · rintro ⟨g, h, rfl⟩; exact hsign g h
  · revert σ; decide
