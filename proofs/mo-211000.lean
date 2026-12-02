import OMAStatements.S_mo_211000
import Mathlib

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have hg : g ∈ commutator G := h ▸ Subgroup.mem_top g
    have := Abelianization.commutator_subset_ker χ hg
    simpa using this
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g, g ∉ commutator G := by
      by_contra hcon; push_neg at hcon
      exact hne (eq_top_iff.mpr fun x _ => hcon x)
    have ha : Abelianization.of g ≠ 1 := by
      intro h1
      apply hg
      have hk : g ∈ (Abelianization.of (G := G)).ker := MonoidHom.mem_ker.mpr h1
      rwa [Abelianization.ker_of] at hk
    haveI : Finite (Abelianization G) := Quotient.finite _
    haveI : NeZero ((Monoid.exponent (Abelianization G) : ℂ)) :=
      ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite)⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Abelianization G) ℂ ha
    have := h (φ.comp Abelianization.of)
    apply hφ
    have := congrArg (fun χ : G →* ℂˣ => χ g) this
    simpa using this
