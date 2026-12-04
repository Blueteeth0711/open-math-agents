import OMAStatements.S_mo_1265
import Mathlib

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  rcases le_or_gt m (2 * k + 1) with h | h
  · have : m ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  · have : (2 * k + 2) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
