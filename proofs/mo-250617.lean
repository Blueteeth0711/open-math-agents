import OMAStatements.S_mo_250617
open Finset OMA.S_mo_250617

namespace OMA.P_mo_250617

lemma key (k n : ℕ) (hk : ∀ π : Equiv.Perm (Fin k), cyc π ∈ range (k + 1)) :
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
      ∑ j ∈ range (k + 1), (univ.filter fun π : Equiv.Perm (Fin k) => cyc π = j).card * n ^ j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cyc) (t := range (k + 1)) (fun π _ => hk π)]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (g := fun _ => n ^ j) (fun π hπ => by rw [(mem_filter.1 hπ).2]), sum_const,
    smul_eq_mul]

end OMA.P_mo_250617

open OMA.P_mo_250617 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k h1 h5 n
  have asc : ∀ m k : ℕ, k.factorial * Nat.choose (m + 1 + k - 1) k = (m + 1).ascFactorial k := by
    intro m k
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    congr 2; omega
  interval_cases k
  · rw [key 1 n (by decide +kernel)]
    have hc : ∀ j ∈ range 2, (univ.filter fun π : Equiv.Perm (Fin 1) => cyc π = j).card
        = [0, 1].getD j 0 := by decide +kernel
    rw [sum_congr rfl fun j hj => by rw [hc j hj]]
    rcases n with _ | m
    · simp [sum_range_succ]
    · rw [asc]; simp [sum_range_succ, Nat.ascFactorial_succ]
  · rw [key 2 n (by decide +kernel)]
    have hc : ∀ j ∈ range 3, (univ.filter fun π : Equiv.Perm (Fin 2) => cyc π = j).card
        = [0, 1, 1].getD j 0 := by decide +kernel
    rw [sum_congr rfl fun j hj => by rw [hc j hj]]
    rcases n with _ | m
    · simp [sum_range_succ]
    · rw [asc]; simp [sum_range_succ, Nat.ascFactorial_succ]; ring
  · rw [key 3 n (by decide +kernel)]
    have hc : ∀ j ∈ range 4, (univ.filter fun π : Equiv.Perm (Fin 3) => cyc π = j).card
        = [0, 2, 3, 1].getD j 0 := by decide +kernel
    rw [sum_congr rfl fun j hj => by rw [hc j hj]]
    rcases n with _ | m
    · simp [sum_range_succ]
    · rw [asc]; simp [sum_range_succ, Nat.ascFactorial_succ]; ring
  · rw [key 4 n (by decide +kernel)]
    have hc : ∀ j ∈ range 5, (univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = j).card
        = [0, 6, 11, 6, 1].getD j 0 := by decide +kernel
    rw [sum_congr rfl fun j hj => by rw [hc j hj]]
    rcases n with _ | m
    · simp [sum_range_succ]
    · rw [asc]; simp [sum_range_succ, Nat.ascFactorial_succ]; ring
  · rw [key 5 n (by decide +kernel)]
    have hc : ∀ j ∈ range 6, (univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = j).card
        = [0, 24, 50, 35, 10, 1].getD j 0 := by decide +kernel
    rw [sum_congr rfl fun j hj => by rw [hc j hj]]
    rcases n with _ | m
    · simp [sum_range_succ]
    · rw [asc]; simp [sum_range_succ, Nat.ascFactorial_succ]; ring
