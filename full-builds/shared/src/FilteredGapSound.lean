import FilteredFirstEdge
import FilteredGapNumbers

/-! Сохранение истинного минимума при отсечении с усиленной ценой первого ребра. -/
namespace FilteredGapSound

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier Erdos1052FirstEdge
open FilteredGapNumbers (suffixUpper pruneAt childrenWith markThreshold)

private abbrev charge (parentKeep : ℕ → Bool) (fuel q : ℕ) : ℚ :=
  deficit (FilteredFirstEdge.factor parentKeep fuel q) q

private abbrev price := FilteredFirstEdge.price

private theorem slot_base (O : List ℕ) (c base : ℕ) (rows : List (ℕ × ℕ)) :
    base ≤ FilteredGapNumbers.slotCap O c base rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rcases row with ⟨q, cost⟩
    simp only [FilteredGapNumbers.slotCap]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

private theorem slot_price {O : List ℕ} {rows : List (ℕ × ℕ)} {q cost label base : ℕ}
    (mem : (q, cost) ∈ rows) (tag : PaletteClosed.tipTag O q = some label) :
    cost ≤ FilteredGapNumbers.slotCap O label base rows := by
  induction rows with
  | nil => simp at mem
  | cons row tail ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · subst row
      simp [FilteredGapNumbers.slotCap, tag]
    · rcases row with ⟨r, value⟩
      simp only [FilteredGapNumbers.slotCap]
      split
      · exact (ih rest).trans (le_max_right _ _)
      · exact ih rest

private theorem open_charge (parentKeep : ℕ → Bool) (fuel : ℕ)
    {P X A : Finset ℕ} {O high : List ℕ} {cap : ℕ}
    (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3) (hX : X ⊆ P) (hA : A ⊆ P)
    (labels : O.toFinset = openMembers X) (tag : ∀ q ∈ A, (tipTag O q).isSome)
    (within : ∀ q ∈ A, q ≤ cap → q ∈ high) :
    let rows := high.map (fun q ↦ (q, price parentKeep fuel q))
    ∑ q ∈ A, charge parentKeep fuel q ≤
      ((O.map (fun c ↦ FilteredGapNumbers.slotCap O c (tipCharge (cap + 1)) rows)).sum : ℚ) /
        suffixScale := by
  classical
  let key := fun q ↦ (tipTag O q).getD 0
  have found (q : ℕ) (hq : q ∈ A) : tipTag O q = some (key q) := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (tag q hq)
    simp [key, hc]
  have label_mem (q : ℕ) (hq : q ∈ A) : key q ∈ O := List.mem_of_find?_eq_some (found q hq)
  have divides (q : ℕ) (hq : q ∈ A) : key q ∣ q + 1 := by
    have proof := List.find?_some (found q hq)
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp proof)
  have inj := open_charge_injective C h3 hX hA key (fun q hq ↦ by
    rw [← labels]
    exact List.mem_toFinset.mpr (label_mem q hq)) divides
  let rows := high.map (fun q ↦ (q, price parentKeep fuel q))
  let value := fun c ↦ FilteredGapNumbers.slotCap O c (tipCharge (cap + 1)) rows
  have bound (q : ℕ) (hq : q ∈ A) : charge parentKeep fuel q ≤ (value (key q) : ℚ) / suffixScale := by
    by_cases small : q ≤ cap
    · apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have in_rows : (q, price parentKeep fuel q) ∈ rows :=
        List.mem_map.mpr ⟨q, within q hq small, rfl⟩
      have same : PaletteClosed.tipTag O q = some (key q) := found q hq
      exact_mod_cast slot_price in_rows same
    · apply ((FilteredFirstEdge.deficit_le_default parentKeep fuel q).trans
        (far_charge_le (lt_of_not_ge small))).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast slot_base O (key q) (tipCharge (cap + 1)) rows
  have total := assigned_sum_le A O.toFinset key (charge parentKeep fuel)
    (fun c ↦ (value c : ℚ) / suffixScale) (fun q hq ↦ List.mem_toFinset.mpr (label_mem q hq))
    inj bound (fun c _ ↦ by positivity)
  exact total.trans (scaled_list_major (f := value) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))

private theorem marked_charge (parentKeep : ℕ → Bool) (fuel : ℕ)
    {M : Finset ℕ} {O high : List ℕ} {budget cap tau : ℕ}
    (hb : M.card ≤ budget) (base : tipCharge (cap + 1) ≤ tau)
    (tag : ∀ q ∈ M, chargedMark O q = true) (within : ∀ q ∈ M, q ≤ cap → q ∈ high) :
    let excess := fun q ↦ FilteredGapNumbers.markExcess O tau (q, price parentKeep fuel q)
    ∑ q ∈ M, charge parentKeep fuel q ≤
      ((budget * tau + (high.map excess).sum : ℕ) : ℚ) / suffixScale := by
  classical
  let excess := fun q ↦ FilteredGapNumbers.markExcess O tau (q, price parentKeep fuel q)
  let fixed := (tau : ℚ) / suffixScale
  have bound (q : ℕ) (hq : q ∈ M) : charge parentKeep fuel q ≤
      fixed + if q ∈ high then (excess q : ℚ) / suffixScale else 0 := by
    by_cases near : q ∈ high
    · rw [if_pos near]
      change _ ≤ (tau : ℚ) / suffixScale + (excess q : ℚ) / suffixScale
      rw [← add_div]
      apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have marked : PaletteClosed.chargedMark O q = true := tag q hq
      have enough : price parentKeep fuel q ≤ tau + excess q := by
        simp only [excess, FilteredGapNumbers.markExcess, marked, if_true]
        omega
      exact_mod_cast enough
    · rw [if_neg near, add_zero]
      have far : cap < q := lt_of_not_ge (fun small ↦ near (within q hq small))
      exact ((FilteredFirstEdge.deficit_le_default parentKeep fuel q).trans (far_charge_le far)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast base) (by positivity))
  have extras : (∑ q ∈ M, if q ∈ high then (excess q : ℚ) / suffixScale else 0) ≤
      ((high.map excess).sum : ℚ) / suffixScale := by
    rw [← Finset.sum_filter]
    apply scaled_list_major
    · intro q hq
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
    · exact fun _ _ ↦ le_rfl
  have allowance : (∑ _ ∈ M, fixed) ≤ ((budget * tau : ℕ) : ℚ) / suffixScale := by
    have nonnegative : 0 ≤ fixed := by dsimp [fixed]; positivity
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    calc
      (M.card : ℚ) * fixed ≤ (budget : ℚ) * fixed :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb) nonnegative
      _ = _ := by dsimp [fixed]; ring
  have total := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib] at total
  dsimp only
  rw [Nat.cast_add, add_div]
  exact total.trans (add_le_add allowance extras)

theorem guaranteed_gap_lt {U X : Finset ℕ} {K H D y cut cap m w : ℕ} {s : SearchState}
    {parentKeep : ℕ → Bool} (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X s) {high : List ℕ}
    (least : ∀ r ∈ U \ X, y ≤ r) (hwt : 0 < w)
    (gap : let L := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D); (m : ℚ) / w ≤ (L - weight X) / L)
    (cover : cut ≤ y → ∀ q ∈ tips U X, q ≤ cap → q ∈ high)
    (kill : suffixUpper (price parentKeep fuel) s.opens s.budget cap cut high * w <
      m * PaletteClosed.suffixScale) : y < cut := by
  classical
  by_contra! large
  let F := tips U X
  let A := F.filter (fun q ↦ (tipTag s.opens q).isSome)
  let J := F \ A
  let B := J.filter (fun q ↦ 3 ∣ q + 1)
  let M := J \ B
  have tail : F ⊆ U \ X := Finset.filter_subset _ _
  have sub : F ⊆ U := fun q hq ↦ (Finset.mem_sdiff.mp (tail hq)).1
  have subA : A ⊆ F := Finset.filter_subset _ _
  have subJ : J ⊆ F := Finset.sdiff_subset
  have subB : B ⊆ J := Finset.filter_subset _ _
  have subM : M ⊆ J := Finset.sdiff_subset
  have h3 : ∀ q ∈ U, q ≠ 3 := fun q hq ↦ by have gt := (C.allow q hq).1; omega
  have known (q : ℕ) (hq : q ∈ F) (small : q ≤ cap) : q ∈ high := cover large q hq small
  have no_label (q : ℕ) (hq : q ∈ J) : tipTag s.opens q = none := by
    cases tag : tipTag s.opens q with
    | none => rfl
    | some c => exact ((Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨subJ hq, by simp [tag]⟩)).elim
  let base := tipCharge (cap + 1)
  let rows := high.map (fun q ↦ (q, price parentKeep fuel q))
  let tau := markThreshold s.opens s.budget base rows
  have a := open_charge parentKeep fuel (A := A) (cap := cap) (high := high) C.forest h3 rep.included
    (subA.trans sub) rep.labels (fun q hq ↦ (Finset.mem_filter.mp hq).2) (fun q hq ↦ known q (subA hq))
  have capB := marked_card_le ((subB.trans subJ).trans tail)
    (fun q (hq : q ∈ B) ↦ (Finset.mem_filter.mp hq).2) rep.remaining
  have b := marked_charge parentKeep fuel (M := B) (O := s.opens) (cap := cap) (high := high) (tau := tau)
    capB (le_max_left _ _) (fun q hq ↦ by
      simp [chargedMark, no_label q (subB hq), Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hq).2])
    (fun q hq ↦ known q (subJ (subB hq)))
  have mer := charge_mer_class (M := M) (cut := cut)
    (fun q hq ↦ (C.forest.hP q (sub (subJ (subM hq)))).1)
    (fun q hq ↦ tip_allowed C (sub (subJ (subM hq))))
    (fun q hq ↦ large.trans (least q (tail (subJ (subM hq)))))
    (fun q hq ↦ pure_of_no_label C rep (subJ (subM hq)) (no_label q (subM hq)) (fun hd ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨subM hq, hd⟩)))
  have c : ∑ q ∈ M, charge parentKeep fuel q ≤ (suffixMer cut : ℚ) / suffixScale :=
    (Finset.sum_le_sum (s := M) (fun q _ ↦ FilteredFirstEdge.deficit_le_default parentKeep fuel q)).trans mer
  have splitA : ∑ q ∈ J, charge parentKeep fuel q + ∑ q ∈ A, charge parentKeep fuel q =
      ∑ q ∈ F, charge parentKeep fuel q := Finset.sum_sdiff subA
  have splitB : ∑ q ∈ M, charge parentKeep fuel q + ∑ q ∈ B, charge parentKeep fuel q =
      ∑ q ∈ J, charge parentKeep fuel q := Finset.sum_sdiff subB
  have total : ∑ q ∈ F, charge parentKeep fuel q ≤
      (suffixUpper (price parentKeep fuel) s.opens s.budget cap cut high : ℚ) / suffixScale := by
    change _ ≤ (((s.opens.map (fun cp ↦ FilteredGapNumbers.slotCap s.opens cp base rows)).sum +
      s.budget * tau + (rows.map (FilteredGapNumbers.markExcess s.opens tau)).sum +
      suffixMer cut : ℕ) : ℚ) / suffixScale
    have map_eq : rows.map (FilteredGapNumbers.markExcess s.opens tau) =
        high.map (fun q ↦ FilteredGapNumbers.markExcess s.opens tau (q, price parentKeep fuel q)) := by
      simp [rows, List.map_map, Function.comp_def]
    rw [map_eq]
    dsimp only at a b
    simp only [Nat.cast_add, add_div] at b ⊢
    linarith only [a, b, c, splitA, splitB]
  have too_small : (suffixUpper (price parentKeep fuel) s.opens s.budget cap cut high : ℚ) / suffixScale <
      (m : ℚ) / w := by
    apply (div_lt_div_iff₀ (by exact_mod_cast suffixScale_pos) (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (gap.trans ((FilteredFirstEdge.target_deficit C rep safeParent fuel).trans total))) too_small

theorem step_with_cut {U X : Finset ℕ} {K H D cut : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (hm : 0 < PaletteClosed.margin K H D s) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧
      y ∈ pruneAt (price parentKeep fuel) s.opens s.budget (PaletteClosed.nextCap K H D s)
        (PaletteClosed.margin K H D s) (PaletteClosed.marginWeight K D s) cut
        (PaletteClosed.candidatesWith candidateKeep s.opens s.budget
          (PaletteClosed.nextLo K H s) (PaletteClosed.nextCap K H D s)) := by
  let st := PaletteOnlyBridge.view s
  let lo := nextLo K H st
  let cap := nextCap K H D st
  let m := Erdos1052Fast.margin K H D st
  let wt := marginWeight K D st
  let L : ℚ := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)
  let xs := PaletteClosed.candidatesWith candidateKeep s.opens s.budget lo cap
  let high := xs.filter (fun q ↦ cut ≤ q)
  obtain ⟨y, hy, least, hlo, hcap, _⟩ := next_of_margin C rep hm
  have hwt : 0 < wt := Nat.mul_pos (Nat.mul_pos C.posK rep.den_pos) (Nat.sub_pos_of_lt C.scale)
  have hL : 0 < L := mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale) (by exact_mod_cast Nat.zero_lt_one.trans C.scale))
  have he : (1 - (m : ℚ) / wt) * L = weight X := margin_scale C rep hm
  have ratio : (m : ℚ) / wt ≤ (L - weight X) / L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [he]
  have uy := (Finset.mem_sdiff.mp hy).1
  have labels : openMembers X ⊆ s.opens.toFinset :=
    (show s.opens.toFinset = openMembers X from rep.labels).symm.subset
  have in_candidates : y ∈ xs := by
    dsimp [xs]
    rw [HintStep.candidates_eq]
    exact PaletteGeneric.min_mem_candidatesWith safeCandidate C.forest rep.included hy least
      (tip_allowed C uy) hlo hcap (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 y uy) rep.remaining labels
  have covering (cut_min : cut ≤ y) (q : ℕ) (hq : q ∈ tips U X) (small : q ≤ cap) : q ∈ high := by
    obtain ⟨rt, no⟩ := Finset.mem_filter.mp hq
    have uq := (Finset.mem_sdiff.mp rt).1
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true (cut_min.trans (least q rt))⟩
    dsimp [xs]
    rw [HintStep.candidates_eq]
    apply PaletteGeneric.mem_candidatesWith_of_children safeCandidate C.forest rep.included rt
      (tip_allowed C uq) (hlo.trans (least q rt)) small
      (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 q uq) _ rep.remaining labels
    intro c hc hc2 hc3 divides
    by_contra absent
    have present := C.forest.s1 c hc hc2 hc3 q uq divides
    exact (no c (Finset.mem_sdiff.mpr ⟨present, absent⟩)) divides
  refine ⟨y, hy, least, ?_⟩
  change y ∈ (if suffixUpper (price parentKeep fuel) s.opens s.budget cap cut high * wt <
    m * PaletteClosed.suffixScale then xs.filter (fun q ↦ q < cut) else xs)
  split
  next kill =>
    have bound := guaranteed_gap_lt safeParent fuel C rep least hwt ratio covering kill
    exact List.mem_filter.mpr ⟨in_candidates, decide_eq_true bound⟩
  next => exact in_candidates

theorem step {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (hm : 0 < PaletteClosed.margin K H D s) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧
      y ∈ childrenWith candidateKeep parentKeep fuel K H D s := by
  unfold childrenWith
  exact step_with_cut safeCandidate safeParent fuel C rep hm

end FilteredGapSound

#print axioms FilteredGapSound.guaranteed_gap_lt
#print axioms FilteredGapSound.step
