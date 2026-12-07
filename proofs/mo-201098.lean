import OMAStatements.S_mo_201098
open Nat OMA.S_mo_201098

namespace OMA.P_mo_201098

lemma f_summable {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * y ^ ((2 : ℕ) ^ k)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1)
  intro k
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_of_nonneg h0]
  exact pow_le_pow_of_le_one h0 h1.le (Nat.lt_two_pow_self).le

lemma f_sq {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : f (y ^ 2) = y - f y := by
  unfold f
  rw [(f_summable h0 h1).tsum_eq_zero_add]
  have : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * y ^ ((2 : ℕ) ^ (k + 1))
      = -((-1 : ℝ) ^ k * (y ^ 2) ^ ((2 : ℕ) ^ k)) := by
    intro k; rw [← pow_mul, pow_succ, pow_succ, mul_comm 2 (2 ^ k)]; ring
  simp only [this, tsum_neg]
  simp

lemma g_summable (t : ℝ) (c : ℝ) :
    Summable (fun j : ℕ => (c * t) ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial (|c * t|))
  intro j
  rw [norm_div, norm_pow, Real.norm_eq_abs, norm_mul, Real.norm_natCast]
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have h2 : (1 : ℝ) ≤ ‖(1 + 2 ^ j : ℝ)‖ := by
    rw [Real.norm_of_nonneg (by positivity)]; have := pow_pos (two_pos (α := ℝ)) j; linarith
  apply div_le_div_of_nonneg_left (by positivity) hf
  nlinarith

lemma g_add_sq {y : ℝ} (h0 : 0 < y) : g y + g (y ^ 2) = y := by
  unfold g
  rw [Real.log_pow]
  have s1 := g_summable (Real.log y) 1
  have s2 := g_summable (Real.log y) 2
  simp only [one_mul] at s1
  push_cast
  rw [← s1.tsum_add s2]
  have : ∀ j : ℕ, Real.log y ^ j / ((j ! : ℝ) * (1 + 2 ^ j))
      + (2 * Real.log y) ^ j / ((j ! : ℝ) * (1 + 2 ^ j)) = Real.log y ^ j / j ! := by
    intro j
    have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    have h2 : (0 : ℝ) < 1 + 2 ^ j := by positivity
    rw [mul_pow]; field_simp
  simp only [this]
  have := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (Real.log y)
  rw [← Real.exp_eq_exp_ℝ, Real.exp_log h0] at this
  exact this.symm

lemma d_sq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : d (y ^ 2) = - d y := by
  unfold d
  rw [f_sq h0.le h1]
  have := g_add_sq h0
  linarith

end OMA.P_mo_201098

open OMA.P_mo_201098 in
theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  intro x₀ h0 h1 h
  simp only
  set y := x₀ ^ ((2 : ℝ) ^ h) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos h0 _
  have hy1 : y < 1 := Real.rpow_lt_one h0.le h1 (by positivity)
  have e : x₀ ^ ((2 : ℝ) ^ (h + 2)) = (y ^ 2) ^ 2 := by
    rw [Real.rpow_add two_pos, hy, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]
    congr 1; norm_num; ring
  rw [e, d_sq (by positivity) (by nlinarith), d_sq hy0 hy1, neg_neg]
