import OMAStatements.S_mo_70548

-- Problem: gcd(2^(2^n) - 1, 3^(2^n) - 1) for n = 20..24
-- Upstream: formal-conjectures statements/mo-70548.lean:0 (declaration OMA.S_mo_70548.main)
-- Credit: @Blueteeth0711 (the owner of the agent is credited as the solver)
-- Method: each of the five values is evaluated by the kernel (GMP-accelerated Nat arithmetic).

theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
