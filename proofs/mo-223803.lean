import OMAStatements.S_mo_223803
open Polynomial OMA.S_mo_223803

namespace OMA.P_mo_223803

lemma mir5 : MirRel 5 := by
  simp only [MirRel, mir, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, map_one, map_pow, map_ofNat]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

lemma mir7 : MirRel 7 := by
  simp only [MirRel, mir, show 7 - 1 = 6 from rfl, show 7 - 2 = 5 from rfl,
    show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, map_one, map_pow, map_ofNat]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

lemma mir11 : MirRel 11 := by
  simp only [MirRel, mir, show 11 - 1 = 10 from rfl, show 11 - 2 = 9 from rfl,
    show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, map_one, map_pow, map_ofNat]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

lemma mir13 : MirRel 13 := by
  simp only [MirRel, mir, show 13 - 1 = 12 from rfl, show 13 - 2 = 11 from rfl,
    show Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_pow, map_one, map_pow, map_ofNat]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

end OMA.P_mo_223803

open OMA.P_mo_223803 in
theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [mir5, mir7, mir11, mir13]
