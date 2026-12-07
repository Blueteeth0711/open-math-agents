import OMAStatements.S_mo_12775

open OMA.S_mo_12775 in
theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  have key : ∀ x y z : V, Adj H x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x y z h
    have h3 := hH _ h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := Finset.card_le_two (a := x) (b := z); simp_all
    · have := Finset.card_le_two (a := x) (b := y)
      rw [show ({x, y, x} : Finset V) = {x, y} by ext; simp; tauto] at h3; omega
    · have := Finset.card_le_two (a := x) (b := y); simp_all
  have perm : ∀ x y z : V, ({x, y, z} : Finset V) = {y, z, x} := by
    intro x y z; ext; simp; tauto
  constructor
  · rintro ⟨i, j, k, ⟨l, h1, h2, h3⟩, h4⟩
    obtain ⟨a1, a2, a3⟩ := key _ _ _ h1
    obtain ⟨b1, b2, b3⟩ := key _ _ _ h2
    obtain ⟨c1, c2, c3⟩ := key _ _ _ h4
    refine ⟨i, j, k, l, c1, c2, a2, c3, a3, b3.symm, h4, h1, ?_, ?_⟩
    · unfold Adj at h3 ⊢; rw [perm]; convert h3 using 1; ext; simp; tauto
    · unfold Adj at h2 ⊢; convert h2 using 1; ext; simp; tauto
  · rintro ⟨a, b, c, d, -, -, -, -, -, -, habc, habd, hacd, hbcd⟩
    refine ⟨a, b, c, ⟨d, habd, ?_, ?_⟩, habc⟩
    · unfold Adj at hbcd ⊢
      convert hbcd using 1
      ext x; simp; tauto
    · unfold Adj at hacd ⊢
      convert hacd using 1
      ext x; simp; tauto
