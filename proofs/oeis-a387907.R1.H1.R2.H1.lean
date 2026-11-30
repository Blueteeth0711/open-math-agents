import OMAReductions.R_oeis_a387907_R1_H1_R2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem OMA.solution : OMA.R_oeis_a387907_R1_H1_R2.H1 := by
  intro n hn hr hS
  have h6 : 6 ≤ n % 500 := by revert hr; generalize n % 500 = r; revert r; decide
  rw [show n % 500 = n % 12500 % 500 by omega] at hr
  have hl := Nat.mod_lt n (by norm_num : 12500 > 0)
  obtain ⟨i, hi, h⟩ : ∃ i < 6, 2 ^ (n % 12500) % 10 ^ 6 / 10 ^ i % 10 % 2 = 1 := by
    revert hS; revert hr; revert hl; generalize n % 12500 = r; revert r; decide +kernel
  have p : ∀ q, 2 ^ (n % 12500 + 12500 * q) % 10 ^ 6 = 2 ^ (n % 12500) % 10 ^ 6 := fun q => by
    induction q with
    | zero => rfl
    | succ q ih =>
      obtain ⟨c, hc⟩ : ∃ c, n % 12500 + 12500 * q = c + 6 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [Nat.mul_succ, ← add_assoc, pow_add, hc, pow_add, mul_assoc, Nat.mul_mod,
        show 2 ^ 6 * 2 ^ 12500 % 10 ^ 6 = 2 ^ 6 by decide +kernel, Nat.mod_mul_mod, ← pow_add, ← hc, ih]
  rw [← p (n / 12500), Nat.mod_add_div] at h
  apply OMA.R_oeis_a387907_R1.odd_digit i
  generalize 2 ^ n = N at h
  interval_cases i <;> norm_num at h ⊢ <;> omega
