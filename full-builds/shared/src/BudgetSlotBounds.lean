import ZeroBudgetSlotBounds

/-! Раздельный учёт цены открытого делителя и общего запаса множителей 3. -/
namespace BudgetSlotBounds

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier

private theorem sum_on_subset {F A : Finset ℕ} (included : A ⊆ F) (f : ℕ → ℚ) :
    (∑ q ∈ F, if q ∈ A then f q else 0) = ∑ q ∈ A, f q := by
  have exactSet : F.filter (fun q ↦ q ∈ A) = A := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨included h, h⟩⟩
  rw [← Finset.sum_filter, exactSet]

theorem guaranteed_gap_lt {U X : Finset ℕ} {K H D y cut m w : ℕ} {s : SearchState}
    {parentKeep : ℕ → Bool} (safeParent : PaletteGeneric.PrimeFilter parentKeep) (parentFuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X s) (least : ∀ q ∈ U \ X, y ≤ q)
    (hwt : 0 < w)
    (gap : let L := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D); (m : ℚ) / w ≤ (L - weight X) / L)
    (value : ℕ → ℕ) (reserve : ℕ) (high : List ℕ) (extra : ℕ → ℕ)
    (tagged : cut ≤ y → ∀ q ∈ tips U X, ∀ c, tipTag s.opens q = some c →
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q ≤
        ((value c + if 3 ∣ q + 1 then reserve else 0 : ℕ) : ℚ) / PaletteClosed.suffixScale)
    (free : cut ≤ y → ∀ q ∈ tips U X, tipTag s.opens q = none → 3 ∣ q + 1 →
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q ≤
        ((reserve + if q ∈ high then extra q else 0 : ℕ) : ℚ) / PaletteClosed.suffixScale)
    (kill : ((s.opens.map value).sum + s.budget * reserve + (high.map extra).sum + PaletteClosed.suffixMer cut) * w <
      m * PaletteClosed.suffixScale) : y < cut := by
  classical
  by_contra! large
  let F := tips U X
  let A := F.filter (fun q ↦ (tipTag s.opens q).isSome)
  let T := F.filter (fun q ↦ 3 ∣ q + 1)
  let B := (T \ A) ∩ high.toFinset
  let M := F \ (A ∪ T)
  let key := fun q ↦ (tipTag s.opens q).getD 0
  let charge := fun q ↦ Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q
  let scale := PaletteClosed.suffixScale
  let slot := fun q ↦ if q ∈ A then (value (key q) : ℚ) / scale else 0
  let mark := fun q ↦ if q ∈ T then (reserve : ℚ) / scale else 0
  let bonus := fun q ↦ if q ∈ B then (extra q : ℚ) / scale else 0
  let mer := fun q ↦ if q ∈ M then charge q else 0
  have hscale : (0 : ℚ) < scale := by dsimp [scale, PaletteClosed.suffixScale]; positivity
  have subA : A ⊆ F := Finset.filter_subset _ _
  have subT : T ⊆ F := Finset.filter_subset _ _
  have subB : B ⊆ F := (Finset.inter_subset_left.trans Finset.sdiff_subset).trans subT
  have subM : M ⊆ F := Finset.sdiff_subset
  have tail : F ⊆ U \ X := Finset.filter_subset _ _
  have inU : ∀ q ∈ F, q ∈ U := fun q hq ↦ (Finset.mem_sdiff.mp (tail hq)).1
  have found (q : ℕ) (hq : q ∈ A) : tipTag s.opens q = some (key q) := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hq).2
    simp [key, hc]
  have none_of_not_mem (q : ℕ) (hq : q ∈ F) (outside : q ∉ A) : tipTag s.opens q = none := by
    cases result : tipTag s.opens q with
    | none => rfl
    | some c => exact (outside (Finset.mem_filter.mpr ⟨hq, by simp [result]⟩)).elim
  have pieces (q : ℕ) (hq : q ∈ F) : charge q ≤ slot q + mark q + bonus q + mer q := by
    by_cases memA : q ∈ A
    · have bound := tagged large q hq _ (found q memA)
      by_cases marked : 3 ∣ q + 1
      · simpa [slot, mark, bonus, mer, T, B, M, hq, memA, marked, Nat.cast_add, add_div, scale] using bound
      · simpa [slot, mark, bonus, mer, T, B, M, hq, memA, marked, scale] using bound
    · by_cases marked : 3 ∣ q + 1
      · have bound := free large q hq (none_of_not_mem q hq memA) marked
        by_cases finite : q ∈ high
        · simpa [slot, mark, bonus, mer, T, B, M, hq, memA, marked, finite, Nat.cast_add, add_div, scale] using bound
        · simpa [slot, mark, bonus, mer, T, B, M, hq, memA, marked, finite, scale] using bound
      · simp [slot, mark, bonus, mer, T, B, M, hq, memA, marked]
  have listed (q : ℕ) (hq : q ∈ A) : key q ∈ s.opens := List.mem_of_find?_eq_some (found q hq)
  have divides (q : ℕ) (hq : q ∈ A) : key q ∣ q + 1 := by
    have divisor := List.find?_some (found q hq)
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divisor)
  have open_key (q : ℕ) (hq : q ∈ A) : key q ∈ openMembers X :=
    rep.labels ▸ List.mem_toFinset.mpr (listed q hq)
  have injective := open_charge_injective C.forest (fun q hq ↦ by
    have gt := (C.allow q hq).1
    omega) rep.included (subA.trans fun q hq ↦ inU q hq) key open_key divides
  have slot_bound : ∑ q ∈ F, slot q ≤ ((s.opens.map value).sum : ℚ) / scale := by
    rw [show (∑ q ∈ F, slot q) = ∑ q ∈ A, (value (key q) : ℚ) / scale from sum_on_subset subA _]
    have assigned := assigned_sum_le A s.opens.toFinset key (fun q ↦ (value (key q) : ℚ) / scale)
      (fun c ↦ (value c : ℚ) / scale) (fun q hq ↦ List.mem_toFinset.mpr (listed q hq)) injective
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by positivity)
    exact assigned.trans (scaled_list_major (f := value) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))
  have mark_bound : ∑ q ∈ F, mark q ≤ ((s.budget * reserve : ℕ) : ℚ) / scale := by
    rw [show (∑ q ∈ F, mark q) = ∑ q ∈ T, (reserve : ℚ) / scale from sum_on_subset subT _]
    have card := marked_card_le (subT.trans tail) (fun q hq ↦ (Finset.mem_filter.mp hq).2) rep.remaining
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc] using
      (mul_le_mul_of_nonneg_right (show (T.card : ℚ) ≤ s.budget by exact_mod_cast card)
        (show (0 : ℚ) ≤ (reserve : ℚ) / scale by positivity))
  have bonus_bound : ∑ q ∈ F, bonus q ≤ ((high.map extra).sum : ℚ) / scale := by
    rw [show (∑ q ∈ F, bonus q) = ∑ q ∈ B, (extra q : ℚ) / scale from sum_on_subset subB _]
    exact scaled_list_major (f := extra) Finset.inter_subset_right (fun _ _ ↦ le_rfl)
  have mer_bound : ∑ q ∈ F, mer q ≤ (suffixMer cut : ℚ) / scale := by
    rw [show (∑ q ∈ F, mer q) = ∑ q ∈ M, charge q from sum_on_subset subM _]
    have estimates := charge_mer_class (M := M) (cut := cut)
      (fun q hq ↦ (C.forest.hP q (inU q (subM hq))).1)
      (fun q hq ↦ tip_allowed C (inU q (subM hq)))
      (fun q hq ↦ large.trans (least q (tail (subM hq)))) (fun q hq ↦ by
        have outside := (Finset.mem_sdiff.mp hq).2
        have noTag : q ∉ A := fun tag ↦ outside (Finset.mem_union.mpr (Or.inl tag))
        have unmarked : ¬ 3 ∣ q + 1 := fun marked ↦ outside
          (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨subM hq, marked⟩)))
        exact pure_of_no_label C rep (subM hq) (none_of_not_mem q (subM hq) noTag) unmarked)
    exact (Finset.sum_le_sum (s := M) (fun q _ ↦ FilteredFirstEdge.deficit_le_default parentKeep parentFuel q)).trans estimates
  have sum_bound := Finset.sum_le_sum pieces
  simp only [Finset.sum_add_distrib] at sum_bound
  have total : ∑ q ∈ F, charge q ≤
      (((s.opens.map value).sum + s.budget * reserve + (high.map extra).sum + suffixMer cut : ℕ) : ℚ) / scale := by
    simp only [Nat.cast_add, add_div]
    exact sum_bound.trans (add_le_add (add_le_add (add_le_add slot_bound mark_bound) bonus_bound) mer_bound)
  have small : (((s.opens.map value).sum + s.budget * reserve + (high.map extra).sum + suffixMer cut : ℕ) : ℚ) /
      scale < (m : ℚ) / w := by
    apply (div_lt_div_iff₀ hscale (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (gap.trans ((FilteredFirstEdge.target_deficit C rep safeParent parentFuel).trans total))) small

end BudgetSlotBounds

#print axioms BudgetSlotBounds.guaranteed_gap_lt
