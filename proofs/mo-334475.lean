import OMAStatements.S_mo_334475
import Mathlib

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n; constructor
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, by rwa [Nat.gcd_eq_left h3], by rwa [Nat.gcd_eq_left h3]⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨_, h1, h2, Nat.gcd_dvd_right x n⟩
