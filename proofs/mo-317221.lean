import OMAStatements.S_mo_317221

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  rcases n with _ | n
  · omega
  · have := hstep n
    have := hprev n (by omega)
    omega
