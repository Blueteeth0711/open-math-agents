import OMAStatements.S_arxiv_2103_02853
import Mathlib

namespace OMA.P_arxiv_2103_02853

open MeasureTheory OMA.S_arxiv_2103_02853

variable {Ω : Type*} [MeasurableSpace Ω]

lemma intg_of_bdd (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using hb ω)

section
variable {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin d → Ω → ℝ}
  {α : Fin d → ℝ} {β N : ℝ}

lemma i1 (h : DirichletMoments μ X α β N) (i : Fin d) : Integrable (X i) μ :=
  intg_of_bdd μ (h.1 i) fun ω => by
    rw [abs_le]; constructor <;> linarith [(h.2.1 i ω).1, (h.2.1 i ω).2]

lemma i2 (h : DirichletMoments μ X α β N) (i j : Fin d) :
    Integrable (fun ω => X i ω * X j ω) μ :=
  intg_of_bdd μ ((h.1 i).mul (h.1 j)) fun ω => by
    have a := h.2.1 i ω; have b := h.2.1 j ω
    rw [abs_le]; constructor <;> nlinarith

lemma i3 (h : DirichletMoments μ X α β N) (i j l : Fin d) :
    Integrable (fun ω => X i ω * X j ω * X l ω) μ :=
  intg_of_bdd μ (((h.1 i).mul (h.1 j)).mul (h.1 l)) fun ω => by
    have a := h.2.1 i ω; have b := h.2.1 j ω; have c := h.2.1 l ω
    have hab : 0 ≤ X i ω * X j ω := mul_nonneg a.1 b.1
    have hab1 : X i ω * X j ω ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hab c.1]

lemma tot_pos (hα : ∀ i, 0 < α i) (hβ : 0 < β) : 0 < tot α β := by
  unfold tot
  have : 0 ≤ ∑ k, α k := Finset.sum_nonneg fun k _ => (hα k).le
  linarith

/-- Appendix A, first lemma, second-order identity: `E[(X_i - r_i)(X_j - r_j)] = ε_N r_i (1_{i=j} - r_j) / (1 + ε_N)`. -/
theorem cov_formula (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hN : 0 < N)
    (h : DirichletMoments μ X α β N) (i j : Fin d) :
    ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) ∂μ =
      epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N) := by
  have hs := tot_pos hα hβ
  have e : (fun ω => (X i ω - rr α β i) * (X j ω - rr α β j)) =
      fun ω => X i ω * X j ω + (-(rr α β j)) * X i ω + (-(rr α β i)) * X j ω
        + rr α β i * rr α β j := by
    funext ω; ring
  rw [e, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const, h.2.2.2.1, h.2.2.1, h.2.2.1]
  · simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, rr, epsN]
    split_ifs with hij
    · subst hij; field_simp; ring
    · field_simp; ring
  all_goals first
    | exact i2 h i j
    | exact (i1 h i).const_mul _
    | exact (i1 h j).const_mul _
    | exact integrable_const _
    | exact ((i2 h i j).add ((i1 h i).const_mul _))
    | exact (((i2 h i j).add ((i1 h i).const_mul _)).add ((i1 h j).const_mul _))
set_option maxHeartbeats 2000000 in
/-- Appendix A, first lemma, third-order identity. -/
theorem third_formula (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hN : 0 < N)
    (h : DirichletMoments μ X α β N) (i j l : Fin d) :
    ∫ ω, (X i ω - rr α β i) * (X j ω - rr α β j) * (X l ω - rr α β l) ∂μ =
      epsN α β N ^ 2 * (4 * rr α β i * rr α β j * rr α β l
        - 2 * rr α β i * rr α β l * (if i = j then 1 else 0)
        - 2 * rr α β j * rr α β l * (if i = l then 1 else 0)
        - 2 * rr α β i * rr α β j * (if j = l then 1 else 0)
        + 2 * rr α β i * (if i = j ∧ j = l then 1 else 0)) /
      ((1 + epsN α β N) * (1 + 2 * epsN α β N)) := by
  have hs := tot_pos hα hβ
  set a := rr α β i; set b := rr α β j; set c := rr α β l
  have e : (fun ω => (X i ω - a) * (X j ω - b) * (X l ω - c)) =
      fun ω => X i ω * X j ω * X l ω + (-c) * (X i ω * X j ω) + (-b) * (X i ω * X l ω)
        + (-a) * (X j ω * X l ω) + (b * c) * X i ω + (a * c) * X j ω + (a * b) * X l ω
        + (-(a * b * c)) := by
    funext ω; ring
  rw [e]
  repeat rw [integral_add]
  repeat rw [integral_const_mul]
  rw [integral_const, h.2.2.2.2, h.2.2.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.1, h.2.2.1, h.2.2.1]
  · simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, a, b, c, rr,
      epsN]
    by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases hjl : j = l
    all_goals first
      | (subst hij; subst hil; simp; field_simp; ring)
      | (subst hij; simp [hil, hjl]; field_simp; ring)
      | (subst hil; simp [hij, hjl]; field_simp; ring)
      | (subst hjl; simp [hij]; field_simp; ring)
      | (simp [hij, hil, hjl]; field_simp; ring)
  all_goals
    repeat' first
      | exact i3 h _ _ _
      | exact i2 h _ _
      | exact i1 h _
      | exact integrable_const _
      | exact (i3 h _ _ _).const_mul _
      | exact (i2 h _ _).const_mul _
      | exact (i1 h _).const_mul _
      | refine Integrable.add ?_ ?_

lemma rr_bounds (hα : ∀ i, 0 < α i) (hβ : 0 < β) (i : Fin d) :
    0 < rr α β i ∧ rr α β i < 1 := by
  have hs := tot_pos hα hβ
  have hle : α i ≤ ∑ k, α k :=
    Finset.single_le_sum (fun k _ => (hα k).le) (Finset.mem_univ i)
  unfold rr
  constructor
  · exact div_pos (hα i) hs
  · rw [div_lt_one hs]; unfold tot; linarith

/-- Appendix A, second lemma, first bound: for every event `E`,
`|E[(X_i - r_i) 1_E]| ≤ ε_N^{1/2} P(Eᶜ)^{1/2}`. -/
theorem event_bound (hα : ∀ i, 0 < α i) (hβ : 0 < β) (hN : 0 < N)
    (h : DirichletMoments μ X α β N) (i : Fin d) (E : Set Ω) (hE : MeasurableSet E) :
    |∫ ω in E, (X i ω - rr α β i) ∂μ| ≤ Real.sqrt (epsN α β N) * Real.sqrt (μ.real Eᶜ) := by
  set r := rr α β i
  set f : Ω → ℝ := fun ω => X i ω - r with hfdef
  have hf : Integrable f μ := (i1 h i).sub (integrable_const r)
  have hf2 : Integrable (fun ω => f ω * f ω) μ := by
    have e : (fun ω => f ω * f ω) = fun ω => X i ω * X i ω + (-(2 * r)) * X i ω + r * r := by
      funext ω; simp only [hfdef]; ring
    rw [e]; exact (((i2 h i i).add ((i1 h i).const_mul _)).add (integrable_const _))
  have h0 : ∫ ω, f ω ∂μ = 0 := by
    simp only [hfdef]
    rw [integral_sub (i1 h i) (integrable_const r), h.2.2.1, integral_const]
    simp [Measure.real, r, rr]
  have hsplit := integral_add_compl hE hf
  rw [h0] at hsplit
  have hEeq : ∫ ω in E, f ω ∂μ = -∫ ω in Eᶜ, f ω ∂μ := by linarith
  change |∫ ω in E, f ω ∂μ| ≤ _
  rw [hEeq, abs_neg]
  set B := ∫ ω in Eᶜ, f ω ∂μ
  set A := ∫ ω in Eᶜ, f ω * f ω ∂μ
  set m := μ.real Eᶜ
  have hm0 : 0 ≤ m := measureReal_nonneg
  -- `A ≤ ε`
  have hAle : A ≤ ∫ ω, f ω * f ω ∂μ :=
    setIntegral_le_integral hf2 (Filter.Eventually.of_forall fun ω => mul_self_nonneg (f ω))
  have hcov := cov_formula hα hβ hN h i i
  simp only [if_true] at hcov
  have hvar : ∫ ω, f ω * f ω ∂μ ≤ epsN α β N := by
    change ∫ ω, (X i ω - rr α β i) * (X i ω - rr α β i) ∂μ ≤ _
    rw [hcov]
    obtain ⟨hr0, hr1⟩ := rr_bounds hα hβ i
    have hε : 0 < epsN α β N := by unfold epsN; exact div_pos one_pos (mul_pos hN (tot_pos hα hβ))
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hε hr0, mul_pos hε (sub_pos.mpr hr1)]
  -- `B² ≤ A m`
  have hBA : B ^ 2 ≤ A * m := by
    rcases hm0.eq_or_lt with hm | hm
    · have hμ : μ Eᶜ = 0 := by
        have : μ.real Eᶜ = 0 := hm.symm
        rwa [measureReal_eq_zero_iff] at this
      have : B = 0 := setIntegral_measure_zero _ hμ
      rw [this, ← hm]; simp
    · have hq : ∀ c : ℝ, 0 ≤ A - 2 * c * B + c ^ 2 * m := by
        intro c
        have hint : ∫ ω in Eᶜ, (f ω - c) * (f ω - c) ∂μ = A - 2 * c * B + c ^ 2 * m := by
          have e : (fun ω => (f ω - c) * (f ω - c)) =
              fun ω => f ω * f ω + (-(2 * c)) * f ω + c ^ 2 := by funext ω; ring
          rw [e, integral_add, integral_add, integral_const_mul, integral_const]
          · simp only [smul_eq_mul, A, B, m, measureReal_restrict_apply_univ]; ring
          · exact hf2.integrableOn
          · exact (hf.const_mul _).integrableOn
          · exact (hf2.integrableOn.add (hf.const_mul _).integrableOn)
          · exact integrableOn_const (by simp) 
        rw [← hint]
        exact setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall
          fun ω => mul_self_nonneg _) |>.trans' le_rfl
      have := hq (B / m)
      have hm' : m ≠ 0 := hm.ne'
      field_simp at this
      nlinarith [this]
  have hfin : B ^ 2 ≤ epsN α β N * m := le_trans hBA (by nlinarith)
  rw [← Real.sqrt_mul (by unfold epsN; exact (div_pos one_pos (mul_pos hN (tot_pos hα hβ))).le)]
  exact Real.abs_le_sqrt hfin
end

end OMA.P_arxiv_2103_02853

open MeasureTheory OMA.S_arxiv_2103_02853 OMA.P_arxiv_2103_02853 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02853.main := by
  intro Ω _ μ _ d X α β N hα hβ hN h
  exact ⟨cov_formula hα hβ hN h, third_formula hα hβ hN h, event_bound hα hβ hN h⟩
