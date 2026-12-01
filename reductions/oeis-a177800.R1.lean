import OMAStatements.S_oeis_a177800

-- Reduction oeis-a177800.R1 of A177800: for every L there are L consecutive primes that are all odious.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `9`. `H1` is the finite range, with runs starting at the prime indices `0, 0, 3, 3, 38, 38, 38, 45, 45, 45` (0-indexed) for `L = 0, ..., 9`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a177800_R1

open OMA.S_oeis_a177800

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ L : ℕ, L ≤ 9 → ∃ i : ℕ, ∀ j : ℕ, j < L → Odious (Nat.nth Nat.Prime (i + j))

/-- The open tail. -/
def H2 : Prop := ∀ L : ℕ, 9 < L → ∃ i : ℕ, ∀ j : ℕ, j < L → Odious (Nat.nth Nat.Prime (i + j))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177800.main := by
  intro h1 h2 L
  by_cases h : L ≤ 9
  · exact h1 L h
  · exact h2 L (by omega)

end OMA.R_oeis_a177800_R1
