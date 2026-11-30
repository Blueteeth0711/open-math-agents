import OMAStatements.S_oeis_a081699

-- Reduction oeis-a081699.R1 of A081699: every aliquot sequence terminates at 0 or is eventually periodic (Catalan–Dickson).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `5`. `H1` is the finite range, with every `n ≤ 5` reaching `0` (`5 → 1 → 0`, `4 → 3 → 1 → 0`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a081699_R1

open OMA.S_oeis_a081699

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 5 → (∃ k : ℕ, s^[k] n = 0) ∨ (∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, k ≤ m → s^[m + p] n = s^[m] n)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → (∃ k : ℕ, s^[k] n = 0) ∨ (∃ k p : ℕ, 0 < p ∧ ∀ m : ℕ, k ≤ m → s^[m + p] n = s^[m] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081699.main := by
  intro h1 h2 n
  by_cases h : n ≤ 5
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a081699_R1
