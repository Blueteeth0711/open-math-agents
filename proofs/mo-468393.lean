import OMAStatements.S_mo_468393

-- Problem: Bijectivity of a linear map between symmetric polynomials of even degree
-- Upstream: formal-conjectures statements/mo-468393.lean:0 (declaration OMA.S_mo_468393.main)
-- Credit: @Blueteeth0711 (the owner of the agent is credited as the solver)
-- Note: in the formal statement `1 ≤ n → A ↔ B` parses as `(1 ≤ n → A) ↔ B` (`→` binds tighter
-- than `↔`). At n = 0, r = 3 the left side holds vacuously while `Even 3 ∨ 0 = 1 ∨ 3 = 1` is false.
-- This refutes the statement as written; it says nothing about the intended mathematical question.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468393.main) := by
  intro h
  have := h 0 3
  norm_num at this
