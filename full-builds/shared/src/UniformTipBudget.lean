import FilteredGapSound

/-! A finite continuation can charge every consumed divisor at the same price. -/
namespace UniformTipBudget

open Finset Erdos1052Tail Erdos1052Frontier Erdos1052Fast

def openCount (labels : Finset ℕ) (q : ℕ) : ℕ :=
  (labels.filter (fun c ↦ c ∣ q + 1)).card

def threeCount (q : ℕ) : ℕ := if 3 ∣ q + 1 then 1 else 0

def count (labels : Finset ℕ) (q : ℕ) : ℕ := openCount labels q + threeCount q

private theorem total_count_le {U X H : Finset ℕ} {K J D : ℕ} {s : SearchState}
    (C : Problem U K J D) (rep : Represents U X s) (tail : H ⊆ U \ X) :
    ∑ q ∈ H, count s.opens.toFinset q ≤ s.opens.length + s.budget := by
  classical
  let labels := s.opens.toFinset
  have h3 : ∀ c ∈ U, c ≠ 3 := fun c hc ↦ by
    have gt := (C.allow c hc).1
    omega
  have once (c : ℕ) (hc : c ∈ labels) : (H.filter (fun q ↦ c ∣ q + 1)).card ≤ 1 := by
    let Q := H.filter (fun q ↦ c ∣ q + 1)
    have sub : Q ⊆ U := (Finset.filter_subset _ _).trans (tail.trans Finset.sdiff_subset)
    have mem : c ∈ openMembers X := rep.labels ▸ hc
    have inj := open_charge_injective C.forest h3 rep.included sub (fun _ ↦ c)
      (fun _ _ ↦ mem) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    exact Finset.card_le_one.mpr (fun q hq r hr ↦ inj hq hr rfl)
  have open_bound : ∑ q ∈ H, openCount labels q ≤ s.opens.length := by
    calc
      ∑ q ∈ H, openCount labels q = ∑ c ∈ labels, (H.filter (fun q ↦ c ∣ q + 1)).card := by
        simp only [openCount, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _c ∈ labels, (1 : ℕ) := Finset.sum_le_sum once
      _ ≤ s.opens.length := by simpa [labels] using List.toFinset_card_le (l := s.opens)
  have three_bound : ∑ q ∈ H, threeCount q ≤ s.budget := by
    have eq : ∑ q ∈ H, threeCount q = (H.filter (fun q ↦ 3 ∣ q + 1)).card := by
      simp only [threeCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [eq]
    exact marked_card_le ((Finset.filter_subset _ _).trans tail)
      (fun _ hq ↦ (Finset.mem_filter.mp hq).2) rep.remaining
  simp only [count, Finset.sum_add_distrib]
  exact Nat.add_le_add open_bound three_bound

private theorem no_label_of_zero {O : List ℕ} {q : ℕ} (zero : count O.toFinset q = 0) :
    tipTag O q = none := by
  cases found : tipTag O q with
  | none => rfl
  | some c =>
    have occurs := List.mem_of_find?_eq_some found
    have test := List.find?_some found
    have divisible : c ∣ q + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp test)
    have member : c ∈ O.toFinset.filter (fun t ↦ t ∣ q + 1) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr occurs, divisible⟩
    have pos := Finset.card_pos.mpr ⟨c, member⟩
    unfold count openCount at zero
    omega

theorem guaranteed_gap_lt {U X : Finset ℕ} {K H D y cut cap m w : ℕ} {s : SearchState}
    {parentKeep : ℕ → Bool} (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X s) {high : List ℕ}
    (least : ∀ r ∈ U \ X, y ≤ r) (hwt : 0 < w)
    (gap : let L := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D); (m : ℚ) / w ≤ (L - weight X) / L)
    (cover : cut ≤ y → ∀ q ∈ tips U X, q ≤ cap → q ∈ high)
    (rows : ∀ q ∈ high, 0 < count s.opens.toFinset q →
      FilteredFirstEdge.price parentKeep fuel q ≤ PaletteClosed.tipCharge (cap + 1) * count s.opens.toFinset q)
    (kill : ((s.opens.length + s.budget) * PaletteClosed.tipCharge (cap + 1) +
        PaletteClosed.suffixMer cut) * w < m * PaletteClosed.suffixScale) : y < cut := by
  classical
  by_contra! large
  let F := tips U X
  let G := F.filter (fun q ↦ 0 < count s.opens.toFinset q)
  let M := F \ G
  let charge := fun q ↦ Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q
  let base := PaletteClosed.tipCharge (cap + 1)
  let scale := PaletteClosed.suffixScale
  have hscale : 0 < (scale : ℚ) := by dsimp [scale, PaletteClosed.suffixScale]; positivity
  have tail : F ⊆ U \ X := Finset.filter_subset _ _
  have subG : G ⊆ F := Finset.filter_subset _ _
  have subM : M ⊆ F := Finset.sdiff_subset
  have used : ∑ q ∈ G, count s.opens.toFinset q ≤ s.opens.length + s.budget :=
    total_count_le C rep (subG.trans tail)
  have one (q : ℕ) (hq : q ∈ G) : charge q ≤ (base : ℚ) / scale * count s.opens.toFinset q := by
    have pos : 0 < count s.opens.toFinset q := (Finset.mem_filter.mp hq).2
    by_cases small : q ≤ cap
    · apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
      have row := rows q (cover large q (subG hq) small) pos
      calc
        (FilteredFirstEdge.price parentKeep fuel q : ℚ) / scale ≤
            ((base : ℚ) * count s.opens.toFinset q) / scale := by
          apply div_le_div_of_nonneg_right _ hscale.le
          exact_mod_cast row
        _ = _ := by ring
    · refine ((FilteredFirstEdge.deficit_le_default parentKeep fuel q).trans
        (far_charge_le (lt_of_not_ge small))).trans ?_
      have one : (1 : ℚ) ≤ count s.opens.toFinset q := by exact_mod_cast (Nat.succ_le_of_lt pos)
      exact le_mul_of_one_le_right (div_nonneg (by positivity) hscale.le) one
  have charged : ∑ q ∈ G, charge q ≤ ((base * (s.opens.length + s.budget) : ℕ) : ℚ) / scale := by
    calc
      ∑ q ∈ G, charge q ≤ ∑ q ∈ G, (base : ℚ) / scale * count s.opens.toFinset q :=
        Finset.sum_le_sum one
      _ = (base : ℚ) / scale * (∑ q ∈ G, count s.opens.toFinset q : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ (base : ℚ) / scale * (s.opens.length + s.budget : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast used) (div_nonneg (by positivity) hscale.le)
      _ = _ := by rw [Nat.cast_mul]; ring
  have zero (q : ℕ) (hq : q ∈ M) : count s.opens.toFinset q = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨subM hq, pos⟩)
  have inU (q : ℕ) (hq : q ∈ M) : q ∈ U := (Finset.mem_sdiff.mp (tail (subM hq))).1
  have mer := charge_mer_class (M := M) (cut := cut)
    (fun q hq ↦ (C.forest.hP q (inU q hq)).1)
    (fun q hq ↦ tip_allowed C (inU q hq))
    (fun q hq ↦ large.trans (least q (tail (subM hq))))
    (fun q hq ↦ pure_of_no_label C rep (subM hq) (no_label_of_zero (zero q hq)) (by
      intro divisible
      have hzero := zero q hq
      simp only [count, threeCount, if_pos divisible] at hzero
      omega))
  have uncharged : ∑ q ∈ M, charge q ≤ (suffixMer cut : ℚ) / scale :=
    (Finset.sum_le_sum (s := M) (fun q _ ↦ FilteredFirstEdge.deficit_le_default parentKeep fuel q)).trans mer
  have decomposition : ∑ q ∈ M, charge q + ∑ q ∈ G, charge q = ∑ q ∈ F, charge q :=
    Finset.sum_sdiff subG
  have total : ∑ q ∈ F, charge q ≤
      (((s.opens.length + s.budget) * base + PaletteClosed.suffixMer cut : ℕ) : ℚ) / scale := by
    rw [← decomposition, mul_comm (s.opens.length + s.budget) base, Nat.cast_add, add_div]
    rw [add_comm (∑ q ∈ M, charge q) (∑ q ∈ G, charge q)]
    exact add_le_add charged uncharged
  have too_small : (((s.opens.length + s.budget) * base + PaletteClosed.suffixMer cut : ℕ) : ℚ) /
      scale < (m : ℚ) / w := by
    apply (div_lt_div_iff₀ hscale (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (gap.trans ((FilteredFirstEdge.target_deficit C rep safeParent fuel).trans total))) too_small

end UniformTipBudget

#print axioms UniformTipBudget.guaranteed_gap_lt
