import OMAStatements.S_mo_158371
open MeasureTheory OnePoint

noncomputable instance : MeasurableSpace (OnePoint ℂ) := borel _
instance : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

namespace OMA.P_mo_158371

lemma toGL_ent (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin 2) :
    (g.toGL : Matrix (Fin 2) (Fin 2) ℂ) i j = g i j := rfl

/-- open vertical strip `a < re z < a+1` in the Riemann sphere -/
def W (a : ℝ) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z | a < z.re ∧ z.re < a + 1}

lemma W_meas (a : ℝ) : MeasurableSet (W a) := by
  apply IsOpen.measurableSet
  rw [W, OnePoint.isOpen_image_coe]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def tr (b : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma tr_smul_coe (b z : ℂ) : (tr b).toGL • (z : OnePoint ℂ) = ((z + b : ℂ) : OnePoint ℂ) := by
  rw [smul_some_eq_ite]
  simp only [toGL_ent]; simp [tr, add_comm]

lemma tr_smul_infty (b : ℂ) : (tr b).toGL • (∞ : OnePoint ℂ) = ∞ := by
  rw [smul_infty_eq_self_iff]; simp only [toGL_ent]; simp [tr]

lemma preimage_W (a : ℝ) (n : ℤ) :
    (fun p : OnePoint ℂ => (tr (n : ℂ)).toGL • p) ⁻¹' W (a + n) = W a := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp [W, tr_smul_infty]
  | coe z =>
    simp only [Set.mem_preimage, tr_smul_coe, W, Set.mem_image, Set.mem_setOf_eq,
      OnePoint.coe_eq_coe, exists_eq_right]
    simp only [Complex.add_re, Complex.intCast_re]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def sw : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma preimage_infty :
    (fun p : OnePoint ℂ => sw.toGL • p) ⁻¹' {∞} = {((0 : ℂ) : OnePoint ℂ)} := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_infty_eq_ite, toGL_ent]; simp [sw]
  | coe z =>
    simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_some_eq_ite, OnePoint.coe_eq_coe]
    simp only [toGL_ent]; simp [sw]

end OMA.P_mo_158371

open OMA.P_mo_158371 in
theorem OMA.solution : type_of% @OMA.S_mo_158371.main := by
  rintro ⟨μ, hpos, hfin, hinv⟩
  have hW : ∀ a : ℝ, μ (W a) = 0 := by
    intro a
    have heq : ∀ n : ℤ, μ (W (a + n)) = μ (W a) := by
      intro n
      rw [← preimage_W a n, (hinv _).measure_preimage (W_meas _).nullMeasurableSet]
    have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => W (a + n)) := by
      intro m n hmn
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨z, ⟨h1, h2⟩, rfl⟩ ⟨w, ⟨h3, h4⟩, hw⟩
      rw [OnePoint.coe_eq_coe] at hw; subst hw
      have e1 : (m : ℝ) < n + 1 := by linarith
      have e2 : (n : ℝ) < m + 1 := by linarith
      have e3 : m < n + 1 := by exact_mod_cast e1
      have e4 : n < m + 1 := by exact_mod_cast e2
      exact hmn (by omega)
    have hsum := measure_iUnion (μ := μ) hdisj (fun n => W_meas (a + n))
    simp only [heq] at hsum
    by_contra h0
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    have := measure_mono (μ := μ) (Set.subset_univ (⋃ n : ℤ, W (a + n)))
    rw [hsum] at this
    exact absurd (lt_of_le_of_lt this hfin) (lt_irrefl _)
  have hC : μ (Set.range ((↑) : ℂ → OnePoint ℂ)) = 0 := by
    apply measure_mono_null (t := (⋃ n : ℤ, W n) ∪ ⋃ n : ℤ, W (n - 1 / 2))
    · rintro _ ⟨z, rfl⟩
      by_cases h : z.re = ⌊z.re⌋
      · right
        refine Set.mem_iUnion.2 ⟨⌊z.re⌋, z, ⟨?_, ?_⟩, rfl⟩ <;> linarith
      · left
        refine Set.mem_iUnion.2 ⟨⌊z.re⌋, z, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne (Int.floor_le _) (Ne.symm h)
        · exact Int.lt_floor_add_one _
    · exact measure_union_null (measure_iUnion_null fun n => hW _)
        (measure_iUnion_null fun n => hW _)
  have hinf : μ {∞} = 0 := by
    have h := (hinv sw).measure_preimage (measurableSet_singleton (∞ : OnePoint ℂ)).nullMeasurableSet
    rw [preimage_infty] at h
    rw [← h]
    exact measure_mono_null (by rintro _ rfl; exact ⟨0, rfl⟩) hC
  have : μ Set.univ = 0 := by
    apply measure_mono_null (t := Set.range ((↑) : ℂ → OnePoint ℂ) ∪ {∞})
    · rintro p -
      induction p using OnePoint.rec with
      | infty => right; rfl
      | coe z => left; exact ⟨z, rfl⟩
    · exact measure_union_null hC hinf
  rw [this] at hpos
  exact lt_irrefl _ hpos
