import OMAStatements.S_mo_301754

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : 0 < 1 + a := by linarith
  constructor
  · intro h
    split_ifs with hfg
    · rw [eq_div_iff h1a.ne']
      rcases le_total 0 (g+w) with hgw | hgw
      · rw [max_eq_right hgw] at h; linarith
      · rw [max_eq_left hgw] at h
        have hw : w = f := by linarith
        have h0 : g + w = 0 := by linarith
        have : w = -g := by linarith
        subst this; nlinarith
    · rcases le_total 0 (g+w) with hgw | hgw
      · rw [max_eq_right hgw] at h
        exfalso; apply hfg; nlinarith
      · rw [max_eq_left hgw] at h; linarith
  · intro h
    split_ifs at h with hfg
    · have hgw : g + w = (f + g) / (1 + a) := by
        rw [h, eq_div_iff h1a.ne']
        field_simp
        ring
      have hnn : 0 ≤ g + w := by rw [hgw]; exact div_nonneg hfg h1a.le
      rw [max_eq_right hnn]
      rw [h]; field_simp; ring
    · have hgw : g + w ≤ 0 := by rw [h]; linarith
      rw [max_eq_left hgw, h]; ring
