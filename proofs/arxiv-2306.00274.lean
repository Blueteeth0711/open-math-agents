import OMAStatements.S_arxiv_2306_00274
import Mathlib

namespace OMA.P_arxiv_2306_00274

open MeasureTheory Finset OMA.S_arxiv_2306_00274

lemma range_pow_nonempty (n : ℕ) : (range (2 ^ n)).Nonempty :=
  nonempty_range_iff.mpr (by positivity)

lemma sum_range_two_mul (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (2 * k), g i = ∑ h ∈ range k, (g (2 * h) + g (2 * h + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

lemma two_pow_succ' (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring

section
variable {ξ : ℝ} {lam : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

lemma cell_sub_unit {n h m : ℕ} (hh : h < 2 ^ n) (hm : m < 2 ^ n) :
    dcell n h m ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((h : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast hh
  have m1 : ((m : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast hm
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  refine ⟨⟨le_trans (by positivity) hx0, ?_⟩, ⟨le_trans (by positivity) hy0, ?_⟩⟩
  · exact (hx1.trans_le ((div_le_one hp).mpr h1)).le
  · exact (hy1.trans_le ((div_le_one hp).mpr m1)).le

lemma cell_nonempty (n h m : ℕ) : (dcell n h m).Nonempty := by
  refine ⟨((h : ℝ) / 2 ^ n, (m : ℝ) / 2 ^ n), ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩ <;>
  · apply div_lt_div_of_pos_right _ (by positivity); linarith

lemma cell_child {n h' m' : ℕ} : dcell (n + 1) h' m' ⊆ dcell n (h' / 2) (m' / 2) := by
  have key : ∀ a : ℕ, ((a / 2 : ℕ) : ℝ) / 2 ^ n ≤ (a : ℝ) / 2 ^ (n + 1) ∧
      ((a : ℝ) + 1) / 2 ^ (n + 1) ≤ (((a / 2 : ℕ) : ℝ) + 1) / 2 ^ n := by
    intro a
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have h1 : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
    have h2 : a + 1 ≤ 2 * (a / 2) + 2 := by omega
    have h1' : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) + 1 ≤ 2 * ((a / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h2
    rw [e]
    constructor
    · rw [div_le_div_iff₀ hp (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) hp]; nlinarith
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨(key h').1.trans hx0, hx1.trans_le (key h').2⟩,
    ⟨(key m').1.trans hy0, hy1.trans_le (key m').2⟩⟩

variable (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
include hf hfpos

lemma f_lower : ∃ c > 0, ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, c ≤ f q.1 q.2 := by
  obtain ⟨q0, hq0, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ hf
  exact ⟨f q0.1 q0.2, hfpos _ hq0.1 _ hq0.2, fun q hq => hmin hq⟩

lemma muStar_pos {n h m : ℕ} (hh : h < 2 ^ n) (hm : m < 2 ^ n) : 0 < muStar f n h m := by
  obtain ⟨c, hc, hcl⟩ := f_lower hf hfpos
  refine lt_of_lt_of_le hc (le_csInf ((cell_nonempty n h m).image _) ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact hcl q (cell_sub_unit hh hm hq)

lemma muStar_mono {n h' m' : ℕ} (hh : h' < 2 ^ (n + 1)) (hm : m' < 2 ^ (n + 1)) :
    muStar f n (h' / 2) (m' / 2) ≤ muStar f (n + 1) h' m' := by
  obtain ⟨c, hc, hcl⟩ := f_lower hf hfpos
  have hh2 : h' / 2 < 2 ^ n := by rw [two_pow_succ'] at hh; omega
  have hm2 : m' / 2 < 2 ^ n := by rw [two_pow_succ'] at hm; omega
  apply csInf_le_csInf
  · refine ⟨c, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hcl q (cell_sub_unit hh2 hm2 hq)
  · exact (cell_nonempty _ _ _).image _
  · exact Set.image_mono cell_child
end

section
variable {ξ : ℝ} {lam : ℝ → ℝ}

lemma cellLam_nonneg (hξ : 0 < ξ) (hlam : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x) {n h : ℕ}
    (hh : h < 2 ^ n) : 0 ≤ cellLam ξ lam n h := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((h : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast hh
  unfold cellLam
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg
  · apply div_le_div_of_nonneg_right (by linarith) hp.le
  · intro x hx
    apply hlam
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hp).mpr h1)⟩

lemma cellLam_split (hint : IntervalIntegrable lam volume 0 1) {n h : ℕ} (hh : h < 2 ^ n) :
    cellLam ξ lam (n + 1) (2 * h) + cellLam ξ lam (n + 1) (2 * h + 1) = cellLam ξ lam n h := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h1 : ((h : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast hh
  have ea : (((2 * h : ℕ) : ℝ)) / 2 ^ (n + 1) = (h : ℝ) / 2 ^ n := by
    rw [e]; push_cast; field_simp
  have eb : (((2 * h + 1 : ℕ) : ℝ)) / 2 ^ (n + 1) = ((2 * h : ℕ) : ℝ) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) := by
    push_cast; ring
  have ec : (((2 * h + 1 : ℕ) : ℝ) + 1) / 2 ^ (n + 1) = ((h : ℝ) + 1) / 2 ^ n := by
    rw [e]; push_cast; field_simp; ring
  have ed : ((2 * h : ℕ) : ℝ) + 1 = ((2 * h + 1 : ℕ) : ℝ) := by push_cast; ring
  unfold cellLam
  rw [← mul_add, ed, ec, ea]
  congr 1
  have sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable lam volume a b := by
    intro a b ha hab hb
    apply hint.mono_set
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha hb
  have hm : (h : ℝ) / 2 ^ n ≤ ((2 * h + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
    rw [eb, ea]; have : (0:ℝ) ≤ 1 / 2 ^ (n + 1) := by positivity
    linarith
  have hm2 : ((2 * h + 1 : ℕ) : ℝ) / 2 ^ (n + 1) ≤ ((h : ℝ) + 1) / 2 ^ n := by
    rw [← ec]; apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h0 : (0 : ℝ) ≤ (h : ℝ) / 2 ^ n := by positivity
  have hle1 : ((h : ℝ) + 1) / 2 ^ n ≤ 1 := (div_le_one hp).mpr h1
  exact intervalIntegral.integral_add_adjacent_intervals (sub _ _ h0 hm (hm2.trans hle1))
    (sub _ _ (h0.trans hm) hm2 hle1)
end

/-- The refined matrix `p'_{h',m'} = p_{⌊h'/2⌋,⌊m'/2⌋} / 2`. -/
noncomputable def refineP (p : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun h' m' => p (h' / 2) (m' / 2) / 2

section
variable {ξ : ℝ} {lam : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  (hξ : 0 < ξ) (hint : IntervalIntegrable lam volume 0 1)
  (hlam : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
  (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
include hξ hint hlam hf hfpos

lemma rhoM_refine {n : ℕ} {p : ℕ → ℕ → ℝ} (hp0 : ∀ h < 2 ^ n, ∀ m < 2 ^ n, 0 ≤ p h m)
    {m' : ℕ} (hm' : m' < 2 ^ (n + 1)) :
    rhoM ξ lam f (n + 1) (refineP p) m' ≤ rhoM ξ lam f n p (m' / 2) := by
  have hm2 : m' / 2 < 2 ^ n := by rw [two_pow_succ'] at hm'; omega
  unfold rhoM
  rw [two_pow_succ', sum_range_two_mul]
  apply sum_le_sum
  intro h hh
  rw [mem_range] at hh
  have hA : 2 * h < 2 ^ (n + 1) := by rw [two_pow_succ']; omega
  have hB : 2 * h + 1 < 2 ^ (n + 1) := by rw [two_pow_succ']; omega
  have d1 : 2 * h / 2 = h := by omega
  have d2 : (2 * h + 1) / 2 = h := by omega
  have μA := muStar_mono hf hfpos hA hm'
  have μB := muStar_mono hf hfpos hB hm'
  rw [d1] at μA; rw [d2] at μB
  have μ0 := muStar_pos hf hfpos hh hm2
  have lA := cellLam_nonneg hξ hlam hA
  have lB := cellLam_nonneg hξ hlam hB
  have hsplit := cellLam_split (ξ := ξ) hint hh
  have pp := hp0 h hh _ hm2
  have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  simp only [refineP, d1, d2]
  rw [← hsplit, e]
  set a := p h (m' / 2)
  set L1 := cellLam ξ lam (n + 1) (2 * h)
  set L2 := cellLam ξ lam (n + 1) (2 * h + 1)
  set M := muStar f n h (m' / 2)
  set M1 := muStar f (n + 1) (2 * h) m'
  set M2 := muStar f (n + 1) (2 * h + 1) m'
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have hM1 : 0 < M1 := μ0.trans_le μA
  have hM2 : 0 < M2 := μ0.trans_le μB
  have t1 : a / 2 * L1 / (M1 / (2 * 2 ^ n)) = (a * L1 * 2 ^ n) / M1 := by field_simp
  have t2 : a / 2 * L2 / (M2 / (2 * 2 ^ n)) = (a * L2 * 2 ^ n) / M2 := by field_simp
  have t3 : a * (L1 + L2) / (M / 2 ^ n) = (a * L1 * 2 ^ n) / M + (a * L2 * 2 ^ n) / M := by
    field_simp
  rw [t1, t2, t3]
  gcongr
end

section
variable {ξ : ℝ} {lam : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  (hξ : 0 < ξ) (hint : IntervalIntegrable lam volume 0 1)
  (hlam : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam x)
  (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f x y)
include hξ hint hlam hf hfpos

lemma sup_nonneg {k : ℕ} {p : ℕ → ℕ → ℝ} (hp : p ∈ P2 ξ lam f k) :
    0 ≤ (range (2 ^ k)).sup' (range_pow_nonempty k) (rhoM ξ lam f k p) := by
  have h0 : 0 < 2 ^ k := by positivity
  refine le_trans ?_ (le_sup' _ (mem_range.mpr h0))
  unfold rhoM
  apply sum_nonneg
  intro h hh
  rw [mem_range] at hh
  have := muStar_pos hf hfpos hh h0
  have := cellLam_nonneg hξ hlam hh
  have := (hp.1 h hh 0 h0).1
  positivity

lemma refine_mem {n : ℕ} {p : ℕ → ℕ → ℝ} (hp : p ∈ P2 ξ lam f n) :
    refineP p ∈ P2 ξ lam f (n + 1) ∧
      (range (2 ^ (n + 1))).sup' (range_pow_nonempty _) (rhoM ξ lam f (n + 1) (refineP p)) ≤
      (range (2 ^ n)).sup' (range_pow_nonempty _) (rhoM ξ lam f n p) := by
  obtain ⟨hbox, hrow, hrho⟩ := hp
  have hp0 : ∀ h < 2 ^ n, ∀ m < 2 ^ n, 0 ≤ p h m := fun h hh m hm => (hbox h hh m hm).1
  have half : ∀ a < 2 ^ (n + 1), a / 2 < 2 ^ n := by
    intro a ha; rw [two_pow_succ'] at ha; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h' hh' m' hm'
    have := hbox _ (half _ hh') _ (half _ hm')
    simp only [refineP]
    constructor <;> linarith [this.1, this.2]
  · intro h' hh'
    simp only [refineP]
    rw [two_pow_succ', sum_range_two_mul]
    rw [← hrow _ (half _ hh')]
    apply sum_congr rfl
    intro m _
    have d1 : 2 * m / 2 = m := by omega
    have d2 : (2 * m + 1) / 2 = m := by omega
    rw [d1, d2]; ring
  · intro m' hm'
    exact (rhoM_refine hξ hint hlam hf hfpos hp0 hm').trans_lt (hrho _ (half _ hm'))
  · apply sup'_le
    intro m' hm'
    rw [mem_range] at hm'
    exact (rhoM_refine hξ hint hlam hf hfpos hp0 hm').trans
      (le_sup' _ (mem_range.mpr (half _ hm')))

/-- Appendix C, lemma "monotonicity of ρ^n" (the `ρ` half): `ρ^{n+1} ≤ ρ^n` for all `n`. -/
theorem rhoN_antitone_step (n : ℕ) : rhoN ξ lam f (n + 1) ≤ rhoN ξ lam f n := by
  have bdd : ∀ k, BddBelow ((fun p => (range (2 ^ k)).sup' (range_pow_nonempty k)
      (rhoM ξ lam f k p)) '' P2 ξ lam f k) := by
    intro k
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact sup_nonneg hξ hint hlam hf hfpos hp
  unfold rhoN
  by_cases hn : (P2 ξ lam f n).Nonempty
  · obtain ⟨p0, hp0⟩ := hn
    have hn1 : (P2 ξ lam f (n + 1)).Nonempty :=
      ⟨_, (refine_mem hξ hint hlam hf hfpos hp0).1⟩
    rw [if_pos hn1, if_pos ⟨p0, hp0⟩]
    exact le_csInf ⟨_, p0, hp0, rfl⟩ (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hm, hle⟩ := refine_mem hξ hint hlam hf hfpos hp
      exact (csInf_le (bdd _) ⟨_, hm, rfl⟩).trans hle)
  · rw [if_neg hn]
    split_ifs with h2
    · obtain ⟨q, hq⟩ := h2
      apply (csInf_le (bdd _) ⟨q, hq, rfl⟩).trans
      apply le_of_lt
      rw [sup'_lt_iff]
      intro m hm
      exact hq.2.2 m (mem_range.mp hm)
    · exact le_rfl
end

end OMA.P_arxiv_2306_00274

open MeasureTheory Finset OMA.S_arxiv_2306_00274 OMA.P_arxiv_2306_00274 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_00274.main := by
  intro ξ lam f hξ hint hlam hf hfpos n
  exact rhoN_antitone_step hξ hint hlam hf hfpos n
