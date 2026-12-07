import OMAStatements.S_mo_472428
open OMA.S_mo_472428

namespace OMA.P_mo_472428
lemma expand {n : ℕ} (lo hi o d : Fin n → ℝ) (hd : normSq d = 1) (v : Vertex n) (t : ℝ) :
    normSq (fun i => point lo hi v i - ray o d t i) =
      normSq (fun i => point lo hi v i - o i)
        - 2 * t * (∑ i, (point lo hi v i - o i) * d i) + t ^ 2 := by
  simp only [normSq, ray] at hd ⊢
  have : ∀ i, (point lo hi v i - (o i + t * d i)) ^ 2 =
      (point lo hi v i - o i) ^ 2 - 2 * t * ((point lo hi v i - o i) * d i) + t ^ 2 * d i ^ 2 := by
    intro i; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd]
  ring

lemma part1 {n : ℕ} (lo hi o d : Fin n → ℝ) (hd : normSq d = 1) (v : Vertex n) :
    IsLeast {r | ∃ t : ℝ, 0 ≤ t ∧ r = normSq (fun i => point lo hi v i - ray o d t i)}
      (distanceSq lo hi o d v) := by
  set s := ∑ i, (point lo hi v i - o i) * d i with hs
  have hD : distanceSq lo hi o d v = normSq (fun i => point lo hi v i - o i) - (max 0 s) ^ 2 := rfl
  constructor
  · refine ⟨max 0 s, le_max_left _ _, ?_⟩
    rw [expand lo hi o d hd, hD, ← hs]
    rcases le_total 0 s with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  · rintro r ⟨t, ht, rfl⟩
    rw [expand lo hi o d hd, hD, ← hs]
    rcases le_total 0 s with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (t - s)]
    · rw [max_eq_left h]; nlinarith

lemma part3 {n : ℕ} (k : ℕ) (p v : Vertex n) (hv : agreesOnPrefix k p v) (w : Vertex n) :
    (agreesOnPrefix k p w ∧ w ≠ v) ↔
      ∃! i : Fin n, k ≤ i.val ∧ agreesOnPrefix (i.val + 1) (nextPrefix v i) w := by
  have key : ∀ i : Fin n, agreesOnPrefix (i.val + 1) (nextPrefix v i) w ↔
      (w i ≠ v i ∧ ∀ j : Fin n, j < i → w j = v j) := by
    intro i
    simp only [agreesOnPrefix, nextPrefix]
    constructor
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · have := h i (by omega); rw [Function.update_self] at this; rw [this]; cases v i <;> simp
      · have := h j (by have : j.val < i.val := hj; omega)
        rwa [Function.update_of_ne (Fin.ne_of_lt hj)] at this
    · rintro ⟨h1, h2⟩ j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · have hj' : j < i := hj
        rw [Function.update_of_ne (Fin.ne_of_lt hj')]; exact h2 j hj'
      · have : j = i := Fin.ext hj
        subst this; rw [Function.update_self]; revert h1; cases w j <;> cases v j <;> simp
  simp only [key]
  constructor
  · rintro ⟨hw, hne⟩
    have hex : (Finset.univ.filter fun j => w j ≠ v j).Nonempty := by
      by_contra h
      apply hne; funext j
      by_contra hj
      exact h ⟨j, by simp [hj]⟩
    set i := (Finset.univ.filter fun j => w j ≠ v j).min' hex with hi
    have hi1 : w i ≠ v i := by
      have := Finset.min'_mem _ hex; simpa using this
    have hmin : ∀ j : Fin n, w j ≠ v j → i ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simp [hj])
    have hik : k ≤ i.val := by
      by_contra h
      apply hi1; rw [hw i (by omega), hv i (by omega)]
    refine ⟨i, ⟨hik, hi1, fun j hj => ?_⟩, ?_⟩
    · by_contra h; exact absurd (hmin j h) (not_le.2 hj)
    · rintro i' ⟨-, h1, h2⟩
      apply le_antisymm
      · by_contra h; push_neg at h; exact hi1 (h2 i h)
      · exact hmin i' h1
  · rintro ⟨i, ⟨hik, h1, h2⟩, -⟩
    refine ⟨fun j hj => ?_, fun h => h1 (h ▸ rfl)⟩
    rw [h2 j (by show j.val < i.val; omega), hv j hj]


lemma card_ge (n k : ℕ) : (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding = Finset.Ico k n := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

lemma part2a {n : ℕ} (lo hi o d : Fin n → ℝ) (k : ℕ) (p : Vertex n) :
    (shortlist lo hi o d k p).card ≤ n - k + 1 := by
  classical
  unfold shortlist samples breakpointTimes
  refine (Finset.card_image_le).trans ((Finset.card_image_le).trans ((Finset.card_insert_le _ _).trans ?_))
  apply Nat.add_le_add_right
  refine (Finset.card_image_le).trans ?_
  rw [← card_ge n k]
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => h.1

lemma part2b {n : ℕ} (lo hi o d : Fin n → ℝ) (k : ℕ) (p : Vertex n) :
    ∀ v ∈ shortlist lo hi o d k p, agreesOnPrefix k p v := by
  classical
  intro v hv
  unfold shortlist at hv
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hv
  intro i hi
  simp [choiceAt, hi]

/-- the coordinatewise choice is optimal at a fixed time -/
lemma choice_opt {n : ℕ} (lo hi o d : Fin n → ℝ) (hlh : ∀ i, lo i < hi i) (k : ℕ) (p w : Vertex n)
    (hw : agreesOnPrefix k p w) (t : ℝ) :
    normSq (fun i => point lo hi (choiceAt lo hi o d k p t) i - ray o d t i) ≤
      normSq (fun i => point lo hi w i - ray o d t i) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  have hl := hlh i
  by_cases hik : i.val < k
  · simp [choiceAt, point, hik, hw i hik]
  · simp only [choiceAt, point, hik, if_false]
    by_cases hm : (lo i + hi i) / 2 ≤ ray o d t i
    · simp only [hm, decide_true, if_true]
      cases w i <;> simp <;> nlinarith
    · simp only [hm, decide_false]
      push_neg at hm
      cases w i <;> simp <;> nlinarith


lemma sample_props (C : Finset ℝ) (a t : ℝ) (hat : a ≤ t) (hmax : ∀ x ∈ C, x ≤ t → x ≤ a) :
    a < (let later := C.filter fun b => a < b
         if h : later.Nonempty then (a + later.min' h) / 2 else a + 1) ∧
    ∀ c ∈ C, a < c → (let later := C.filter fun b => a < b
         if h : later.Nonempty then (a + later.min' h) / 2 else a + 1) < c ∧ t < c := by
  dsimp only
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter] at hm
    refine ⟨by linarith [hm.2], fun c hc hac => ⟨?_, ?_⟩⟩
    · have : (C.filter fun b => a < b).min' h ≤ c := Finset.min'_le _ _ (by simp [hc, hac])
      linarith [hm.2]
    · by_contra hct; push_neg at hct; linarith [hmax c hc hct]
  · refine ⟨by linarith, fun c hc hac => ?_⟩
    exact absurd ⟨c, by simp [hc, hac]⟩ h

lemma same_dist {n : ℕ} (lo hi o d : Fin n → ℝ) (k : ℕ) (p : Vertex n) (a σ t : ℝ)
    (ha0 : 0 ≤ a) (hat : a ≤ t) (haσ : a < σ)
    (hC : ∀ c ∈ breakpointTimes lo hi o d k, a < c → σ < c ∧ t < c) :
    normSq (fun i => point lo hi (choiceAt lo hi o d k p σ) i - ray o d t i) =
      normSq (fun i => point lo hi (choiceAt lo hi o d k p t) i - ray o d t i) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hik : i.val < k
  · simp [point, choiceAt, hik]
  set m := (lo i + hi i) / 2 with hmdef
  by_cases hmid : ray o d t i = m
  · simp only [choiceAt, point, hik, if_false, hmid]
    split_ifs <;> ring
  · have hdec : (m ≤ ray o d σ i ↔ m ≤ ray o d t i) := by
      by_contra hne
      have hd : d i ≠ 0 := by
        intro h0; apply hne; simp [ray, h0]
      set τ := (m - o i) / d i with hτ
      have hr : ∀ s, ray o d s i - m = d i * (s - τ) := by
        intro s; simp only [ray, hτ]; field_simp; ring
      have hprod : (σ - τ) * (t - τ) ≤ 0 := by
        have h1 : (ray o d σ i - m) * (ray o d t i - m) ≤ 0 := by
          by_cases h2 : m ≤ ray o d σ i
          · have : ray o d t i < m := by by_contra h3; push_neg at h3; exact hne ⟨fun _ => h3, fun _ => h2⟩
            nlinarith
          · push_neg at h2
            have : m ≤ ray o d t i := by by_contra h3; push_neg at h3; exact hne ⟨fun h => absurd h (not_le.2 h2), fun h => absurd h (not_le.2 h3)⟩
            nlinarith
        rw [hr, hr] at h1
        have : 0 < d i ^ 2 := by positivity
        nlinarith
      have htτ : t ≠ τ := by
        intro h; apply hmid; have := hr t; rw [h, sub_self, mul_zero] at this; rw [h]; linarith
      have hτa : a < τ := by
        by_contra h; push_neg at h
        have h1 : 0 < σ - τ := by linarith
        have h2 : 0 ≤ t - τ := by linarith
        have : (σ - τ) * (t - τ) = 0 := le_antisymm hprod (by positivity)
        rcases mul_eq_zero.1 this with h3 | h3
        · linarith
        · exact htτ (by linarith)
      have hτC : τ ∈ breakpointTimes lo hi o d k := by
        unfold breakpointTimes
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨i, ⟨by omega, hd, ?_⟩, ?_⟩
        · show 0 < ((lo i + hi i) / 2 - o i) / d i
          rw [← hmdef, ← hτ]; linarith
        · show ((lo i + hi i) / 2 - o i) / d i = τ
          rw [← hmdef, ← hτ]
      obtain ⟨h1, h2⟩ := hC τ hτC hτa
      nlinarith
    simp only [choiceAt, point, hik, if_false]
    by_cases h : m ≤ ray o d t i
    · have h' := hdec.2 h; simp [← hmdef, h, h']
    · have h' : ¬ m ≤ ray o d σ i := fun h'' => h (hdec.1 h'')
      simp [← hmdef, h, h']

lemma part2c {n : ℕ} (lo hi o d : Fin n → ℝ) (hlh : ∀ i, lo i < hi i) (hd : normSq d = 1)
    (k : ℕ) (p : Vertex n) :
    ∃ v ∈ shortlist lo hi o d k p, ∀ w, agreesOnPrefix k p w →
      distanceSq lo hi o d v ≤ distanceSq lo hi o d w := by
  classical
  obtain ⟨ws, hws, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun w : Vertex n => agreesOnPrefix k p w) (distanceSq lo hi o d)
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i _ => rfl⟩⟩
  obtain ⟨t, ht, heq⟩ := (part1 lo hi o d hd ws).1
  set C := breakpointTimes lo hi o d k with hCdef
  have hAne : ((insert 0 C).filter fun x => x ≤ t).Nonempty := ⟨0, by simp [ht]⟩
  set a := ((insert 0 C).filter fun x => x ≤ t).max' hAne with hadef
  have haA := Finset.max'_mem _ hAne
  rw [← hadef] at haA
  simp only [Finset.mem_filter] at haA
  have ha0 : 0 ≤ a := Finset.le_max' _ 0 (by simp [ht])
  have hmax : ∀ x ∈ C, x ≤ t → x ≤ a := fun x hx hxt =>
    Finset.le_max' _ x (by simp [hx, hxt])
  obtain ⟨haσ, hC⟩ := sample_props C a t haA.2 hmax
  set σ := (let later := C.filter fun b => a < b
         if h : later.Nonempty then (a + later.min' h) / 2 else a + 1) with hσdef
  have hσs : σ ∈ samples C := by
    unfold samples
    exact Finset.mem_image_of_mem _ haA.1
  refine ⟨choiceAt lo hi o d k p σ, ?_, fun w hw => ?_⟩
  · unfold shortlist; exact Finset.mem_image_of_mem _ hσs
  calc distanceSq lo hi o d (choiceAt lo hi o d k p σ)
      ≤ normSq (fun i => point lo hi (choiceAt lo hi o d k p σ) i - ray o d t i) :=
        (part1 lo hi o d hd _).2 ⟨t, ht, rfl⟩
    _ = normSq (fun i => point lo hi (choiceAt lo hi o d k p t) i - ray o d t i) :=
        same_dist lo hi o d k p a σ t ha0 haA.2 haσ hC
    _ ≤ normSq (fun i => point lo hi ws i - ray o d t i) :=
        choice_opt lo hi o d hlh k p ws (by simpa using hws) t
    _ = distanceSq lo hi o d ws := heq.symm
    _ ≤ distanceSq lo hi o d w := hmin w (by simpa using hw)

end OMA.P_mo_472428

open OMA.P_mo_472428 in
theorem OMA.solution : type_of% @OMA.S_mo_472428.main := by
  intro n lo hi o d hbox hd
  have hlh : ∀ i, lo i < hi i := fun i => (hbox i).1
  refine ⟨fun v => part1 lo hi o d hd v, fun k p _ => ?_, fun k p v hv w => part3 k p v hv w⟩
  exact ⟨part2a lo hi o d k p, part2b lo hi o d k p, part2c lo hi o d hlh hd k p⟩
