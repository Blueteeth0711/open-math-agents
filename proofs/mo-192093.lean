import OMAStatements.S_mo_192093
open Filter Topology OMA.S_mo_192093

namespace OMA.P_mo_192093

/-- block parity of step `n` -/
def ev (n : ℕ) : Prop := Even (Nat.log 100 (n - 1))
instance : DecidablePred ev := fun n => by unfold ev; infer_instance

noncomputable def Mx (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ev n then !![1, 0; 1 / (n : ℝ), 1 - 1 / (n : ℝ)]
  else !![1 - 1 / (n : ℝ), 1 / (n : ℝ); 0, 1]

lemma inv_le (n : ℕ) : 1 / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

lemma trans (n : ℕ) : IsTransition (Mx n) := by
  have h1 := inv_le n
  have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [one_div] at h1 h0
  unfold Mx
  split_ifs
  · refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
      simp [Fin.sum_univ_two] <;> linarith
  · refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
      simp [Fin.sum_univ_two] <;> linarith

lemma tend : Tendsto Mx atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have key : ∀ n, |Mx n i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 / (n : ℝ) := by
    intro n
    have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
    unfold Mx; split_ifs <;> fin_cases i <;> fin_cases j <;> simp [abs_of_nonneg h0]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact key n) hr

lemma prod_succ (n : ℕ) : prodUpTo Mx (n + 1) = prodUpTo Mx n * Mx (n + 1) := by
  simp [prodUpTo, List.range_succ, List.prod_append]

noncomputable def y (n : ℕ) : ℝ := prodUpTo Mx n 0 0
noncomputable def z (n : ℕ) : ℝ := prodUpTo Mx n 0 1

lemma y_succ (n : ℕ) : y (n + 1) = y n * Mx (n + 1) 0 0 + z n * Mx (n + 1) 1 0 := by
  simp [y, z, prod_succ, Matrix.mul_apply, Fin.sum_univ_two]
lemma z_succ (n : ℕ) : z (n + 1) = y n * Mx (n + 1) 0 1 + z n * Mx (n + 1) 1 1 := by
  simp [y, z, prod_succ, Matrix.mul_apply, Fin.sum_univ_two]

lemma inv (n : ℕ) : 0 ≤ y n ∧ 0 ≤ z n ∧ y n + z n = 1 := by
  induction n with
  | zero => simp [y, z, prodUpTo]
  | succ n ih =>
    obtain ⟨hy, hz, hs⟩ := ih
    have h1 := inv_le (n + 1)
    have h0 : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    rw [y_succ, z_succ]
    unfold Mx
    split_ifs <;> simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] <;>
      refine ⟨by nlinarith, by nlinarith, by linarith⟩

lemma log_eq (k m : ℕ) (h1 : 100 ^ k ≤ m) (h2 : m < 100 ^ (k + 1)) : Nat.log 100 m = k :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- on an even block, `z` decays like `a/n` -/
lemma z_bound (k : ℕ) (hk : Even k) :
    ∀ j, 100 ^ k + j ≤ 100 ^ (k + 1) →
      z (100 ^ k + j) ≤ ((100 : ℝ) ^ k) / ((100 ^ k + j : ℕ) : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro _
    have := (inv (100 ^ k)).2.2; have := (inv (100 ^ k)).1
    rw [add_zero]; push_cast; rw [div_self (by positivity)]; linarith
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have hev : ev (100 ^ k + j + 1) := by
      unfold ev; rw [show 100 ^ k + j + 1 - 1 = 100 ^ k + j by omega, log_eq k _ (by omega) (by omega)]
      exact hk
    rw [← add_assoc, z_succ]
    unfold Mx; rw [if_pos hev]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_zero, zero_add]
    have hz := (inv (100 ^ k + j)).2.1
    have hp : (0 : ℝ) < ((100 ^ k + j : ℕ) : ℝ) := by positivity
    have e : (1 : ℝ) - 1 / ((100 ^ k + j + 1 : ℕ) : ℝ)
        = ((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]
    calc z (100 ^ k + j) * (((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ))
        ≤ ((100 : ℝ) ^ k) / ((100 ^ k + j : ℕ) : ℝ) *
            (((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((100 : ℝ) ^ k) / ((100 ^ k + (j + 1) : ℕ) : ℝ) := by
          rw [← add_assoc]; field_simp

/-- on an odd block, `y` decays like `a/n` -/
lemma y_bound (k : ℕ) (hk : ¬ Even k) :
    ∀ j, 100 ^ k + j ≤ 100 ^ (k + 1) →
      y (100 ^ k + j) ≤ ((100 : ℝ) ^ k) / ((100 ^ k + j : ℕ) : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro _
    have := (inv (100 ^ k)).2.2; have := (inv (100 ^ k)).2.1
    rw [add_zero]; push_cast; rw [div_self (by positivity)]; linarith
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have hev : ¬ ev (100 ^ k + j + 1) := by
      unfold ev; rw [show 100 ^ k + j + 1 - 1 = 100 ^ k + j by omega, log_eq k _ (by omega) (by omega)]
      exact hk
    rw [← add_assoc, y_succ]
    unfold Mx; rw [if_neg hev]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_zero, add_zero]
    have hp : (0 : ℝ) < ((100 ^ k + j : ℕ) : ℝ) := by positivity
    have e : (1 : ℝ) - 1 / ((100 ^ k + j + 1 : ℕ) : ℝ)
        = ((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]
    calc y (100 ^ k + j) * (((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ))
        ≤ ((100 : ℝ) ^ k) / ((100 ^ k + j : ℕ) : ℝ) *
            (((100 ^ k + j : ℕ) : ℝ) / ((100 ^ k + j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((100 : ℝ) ^ k) / ((100 ^ k + (j + 1) : ℕ) : ℝ) := by
          rw [← add_assoc]; field_simp

/-- in the window `(10·100^k, 100^(k+1)]`, the bound is at most `1/10` -/
lemma window (k n : ℕ) (h1 : 10 * 100 ^ k < n) (h2 : n ≤ 100 ^ (k + 1)) :
    (Even k → 9 / 10 ≤ y n) ∧ (¬ Even k → y n ≤ 1 / 10) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 100 ^ k + j := ⟨n - 100 ^ k, by omega⟩
  have hb : ((100 : ℝ) ^ k) / ((100 ^ k + j : ℕ) : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    have : (10 * 100 ^ k : ℝ) < ((100 ^ k + j : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have := z_bound k hk j h2; have := (inv (100 ^ k + j)).2.2; linarith
  · have := y_bound k hk j h2; linarith

noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, y n

lemma ces_apply (N : ℕ) : cesaro Mx N 0 0 = (N : ℝ)⁻¹ * S N := by
  simp [cesaro, S, y, Matrix.sum_apply]

lemma S_window (k : ℕ) :
    S (100 ^ (k + 1)) - S (10 * 100 ^ k) = ∑ n ∈ Finset.Ioc (10 * 100 ^ k) (100 ^ (k + 1)), y n := by
  unfold S
  have hsub : Finset.Icc 1 (10 * 100 ^ k) ⊆ Finset.Icc 1 (100 ^ (k + 1)) :=
    Finset.Icc_subset_Icc le_rfl (by rw [pow_succ]; nlinarith [Nat.one_le_pow k 100 (by norm_num)])
  rw [← Finset.sum_sdiff hsub]
  have : Finset.Icc 1 (100 ^ (k + 1)) \ Finset.Icc 1 (10 * 100 ^ k)
      = Finset.Ioc (10 * 100 ^ k) (100 ^ (k + 1)) := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    have := Nat.one_le_pow k 100 (by norm_num); omega
  rw [this]; ring

end OMA.P_mo_192093

open OMA.P_mo_192093 in
theorem OMA.solution : type_of% @OMA.S_mo_192093.main := by
  refine ⟨Mx, trans, tend, ?_⟩
  rintro ⟨L, hL⟩
  set ℓ := L 0 0
  have hA : Tendsto (fun N => cesaro Mx N 0 0) atTop (𝓝 ℓ) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL 0) 0
  -- window averages
  set W : ℕ → ℝ := fun k => (S (100 ^ (k + 1)) - S (10 * 100 ^ k)) / (90 * (100 : ℝ) ^ k)
  have hW : ∀ k, W k = (10 * cesaro Mx (100 ^ (k + 1)) 0 0 - cesaro Mx (10 * 100 ^ k) 0 0) / 9 := by
    intro k
    simp only [W, ces_apply]
    have hp : (0 : ℝ) < (100 : ℝ) ^ k := by positivity
    push_cast
    field_simp
    ring
  have hg : Tendsto (fun k : ℕ => 100 ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) (r := 100) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun k : ℕ => 10 * 100 ^ k) atTop atTop :=
    Tendsto.const_mul_atTop' (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) (r := 100) (by norm_num))
  have hWl : Tendsto W atTop (𝓝 ℓ) := by
    have := ((hA.comp hg).const_mul 10).sub (hA.comp hf)
    have := this.div_const 9
    rw [show (10 * ℓ - ℓ) / 9 = ℓ by ring] at this
    exact this.congr fun k => (hW k).symm
  have hcard : ∀ k, ((Finset.Ioc (10 * 100 ^ k) (100 ^ (k + 1))).card : ℝ) = 90 * (100 : ℝ) ^ k := by
    intro k
    rw [Nat.card_Ioc, Nat.cast_sub (by rw [pow_succ]; nlinarith [Nat.one_le_pow k 100 (by norm_num)])]
    push_cast; ring
  have hev : ∀ k, Even k → 9 / 10 ≤ W k := by
    intro k hk
    simp only [W]
    rw [le_div_iff₀ (by positivity), S_window, ← hcard]
    have := Finset.card_nsmul_le_sum (Finset.Ioc (10 * 100 ^ k) (100 ^ (k + 1))) y (9 / 10)
      (fun n hn => (window k n (Finset.mem_Ioc.1 hn).1 (Finset.mem_Ioc.1 hn).2).1 hk)
    rw [nsmul_eq_mul] at this; linarith
  have hod : ∀ k, ¬ Even k → W k ≤ 1 / 10 := by
    intro k hk
    simp only [W]
    rw [div_le_iff₀ (by positivity), S_window, ← hcard]
    have := Finset.sum_le_card_nsmul (Finset.Ioc (10 * 100 ^ k) (100 ^ (k + 1))) y (1 / 10)
      (fun n hn => (window k n (Finset.mem_Ioc.1 hn).1 (Finset.mem_Ioc.1 hn).2).2 hk)
    rw [nsmul_eq_mul] at this; linarith
  have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    Tendsto.const_mul_atTop' (by norm_num) tendsto_id
  have h3 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp h2
  have lo : 9 / 10 ≤ ℓ := ge_of_tendsto (hWl.comp h2)
    (Eventually.of_forall fun m => hev _ (even_two_mul m))
  have hi : ℓ ≤ 1 / 10 := le_of_tendsto (hWl.comp h3)
    (Eventually.of_forall fun m => hod _ (by simp [Nat.not_even_iff_odd]))
  linarith
