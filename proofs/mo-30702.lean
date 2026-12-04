import OMAStatements.S_mo_30702
import Mathlib

-- Credit: @Blueteeth0711

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by positivity
  have hab : a + b ≠ 0 := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2) =
      (b * (a + b + c) / ((b + c) ^ 2 * (a + b) ^ 2)) *
        ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) := by
    field_simp
    ring
  have hpos : 0 < b * (a + b + c) / ((b + c) ^ 2 * (a + b) ^ 2) := by positivity
  have hP : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  have hiff : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right hpos.ne']
  refine ⟨hiff, fun h => ?_⟩
  have h2 := hiff.mp h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · linarith
