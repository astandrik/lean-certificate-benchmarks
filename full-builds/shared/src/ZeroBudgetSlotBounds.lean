import TipProgressionBound
import UniformTipBudgetStep

/-! Порог следующего минимума из доказанных верхних оценок для отдельных делителей. -/
namespace ZeroBudgetSlotBounds

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier

theorem unmarked {U X : Finset ℕ} {s : SearchState} (rep : Represents U X s)
    (budget : s.budget = 0) {q : ℕ} (mem : q ∈ U \ X) : ¬ 3 ∣ q + 1 := by
  intro divides
  have sub : ({q} : Finset ℕ) ⊆ U \ X := Finset.singleton_subset_iff.mpr mem
  have card := marked_card_le sub (fun r hr ↦ by simpa [Finset.mem_singleton.mp hr] using divides)
    rep.remaining
  simp [budget] at card

theorem guaranteed_gap_lt {U X : Finset ℕ} {K H D y cut cap m w : ℕ} {s : SearchState}
    {parentKeep : ℕ → Bool} (safeParent : PaletteGeneric.PrimeFilter parentKeep) (parentFuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X s)
    (budget : s.budget = 0) (least : ∀ q ∈ U \ X, y ≤ q) (hwt : 0 < w)
    (gap : let L := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D); (m : ℚ) / w ≤ (L - weight X) / L)
    {high : List ℕ} (cover : cut ≤ y → ∀ q ∈ tips U X, q ≤ cap → q ∈ high)
    (value : ℕ → ℕ)
    (rows : ∀ q ∈ high, ∀ c, tipTag s.opens q = some c → FilteredFirstEdge.price parentKeep parentFuel q ≤ value c)
    (far : ∀ q ∈ U \ X, ∀ c ∈ s.opens, c ∣ q + 1 → cap < q →
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q ≤
        (value c : ℚ) / PaletteClosed.suffixScale)
    (kill : ((s.opens.map value).sum + PaletteClosed.suffixMer cut) * w < m * PaletteClosed.suffixScale) :
    y < cut := by
  classical
  by_contra! large
  let F := tips U X
  let A := F.filter (fun q ↦ (tipTag s.opens q).isSome)
  let M := F \ A
  let key := fun q ↦ (tipTag s.opens q).getD 0
  let charge := fun q ↦ Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q
  let scale := PaletteClosed.suffixScale
  have positive : (0 : ℚ) < scale := by dsimp [scale, PaletteClosed.suffixScale]; positivity
  have subA : A ⊆ F := Finset.filter_subset _ _
  have subM : M ⊆ F := Finset.sdiff_subset
  have tail : F ⊆ U \ X := Finset.filter_subset _ _
  have inU : ∀ q ∈ F, q ∈ U := fun q hq ↦ (Finset.mem_sdiff.mp (tail hq)).1
  have found (q : ℕ) (hq : q ∈ A) : tipTag s.opens q = some (key q) := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hq).2
    simp [key, hc]
  have listed (q : ℕ) (hq : q ∈ A) : key q ∈ s.opens := List.mem_of_find?_eq_some (found q hq)
  have divides (q : ℕ) (hq : q ∈ A) : key q ∣ q + 1 := by
    have divisor := List.find?_some (found q hq)
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divisor)
  have open_key (q : ℕ) (hq : q ∈ A) : key q ∈ openMembers X :=
    rep.labels ▸ List.mem_toFinset.mpr (listed q hq)
  have injective := open_charge_injective C.forest (fun q hq ↦ by
    have gt := (C.allow q hq).1
    omega) rep.included (subA.trans fun q hq ↦ inU q hq) key open_key divides
  have one (q : ℕ) (hq : q ∈ A) : charge q ≤ (value (key q) : ℚ) / scale := by
    by_cases near : q ≤ cap
    · apply (FilteredFirstEdge.deficit_le_price parentKeep parentFuel q).trans
      exact div_le_div_of_nonneg_right (by exact_mod_cast rows q (cover large q (subA hq) near) _ (found q hq)) positive.le
    · exact far q (tail (subA hq)) _ (listed q hq) (divides q hq) (lt_of_not_ge near)
  have tagged := assigned_sum_le A s.opens.toFinset key charge (fun c ↦ (value c : ℚ) / scale)
    (fun q hq ↦ List.mem_toFinset.mpr (listed q hq)) injective one (fun _ _ ↦ by positivity)
  have tagged_bound : ∑ q ∈ A, charge q ≤ ((s.opens.map value).sum : ℚ) / scale :=
    tagged.trans (scaled_list_major (f := value) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))
  have no_label (q : ℕ) (hq : q ∈ M) : tipTag s.opens q = none := by
    cases tag : tipTag s.opens q with
    | none => rfl
    | some c => exact ((Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨subM hq, by simp [tag]⟩)).elim
  have mer := charge_mer_class (M := M) (cut := cut)
    (fun q hq ↦ (C.forest.hP q (inU q (subM hq))).1)
    (fun q hq ↦ tip_allowed C (inU q (subM hq)))
    (fun q hq ↦ large.trans (least q (tail (subM hq))))
    (fun q hq ↦ pure_of_no_label C rep (subM hq) (no_label q hq) (unmarked rep budget (tail (subM hq))))
  have rest : ∑ q ∈ M, charge q ≤ (suffixMer cut : ℚ) / scale :=
    (Finset.sum_le_sum (s := M) (fun q _ ↦ FilteredFirstEdge.deficit_le_default parentKeep parentFuel q)).trans mer
  have decomposition : ∑ q ∈ M, charge q + ∑ q ∈ A, charge q = ∑ q ∈ F, charge q :=
    Finset.sum_sdiff subA
  have total : ∑ q ∈ F, charge q ≤ (((s.opens.map value).sum + suffixMer cut : ℕ) : ℚ) / scale := by
    rw [← decomposition, Nat.cast_add, add_div, add_comm (∑ q ∈ M, charge q)]
    exact add_le_add tagged_bound rest
  have small : (((s.opens.map value).sum + suffixMer cut : ℕ) : ℚ) / scale < (m : ℚ) / w := by
    apply (div_lt_div_iff₀ positive (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (gap.trans ((FilteredFirstEdge.target_deficit C rep safeParent parentFuel).trans total))) small

theorem next_before {U X : Finset ℕ} {K H D cut : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (parentFuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (budget : s.budget = 0) (hm : 0 < PaletteClosed.margin K H D s) (value : ℕ → ℕ)
    (rows : ∀ q ∈ UniformTipBudget.highCandidates candidateKeep K H D cut s, ∀ c,
      PaletteClosed.tipTag s.opens q = some c → FilteredFirstEdge.price parentKeep parentFuel q ≤ value c)
    (far : ∀ q ∈ U \ X, ∀ c ∈ s.opens, c ∣ q + 1 → PaletteClosed.nextCap K H D s < q →
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep parentFuel q) q ≤
        (value c : ℚ) / PaletteClosed.suffixScale)
    (kill : ((s.opens.map value).sum + PaletteClosed.suffixMer cut) * PaletteClosed.marginWeight K D s <
      PaletteClosed.margin K H D s * PaletteClosed.suffixScale) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧ y < cut := by
  let st := PaletteOnlyBridge.view s
  let cap := nextCap K H D st
  let m := Erdos1052Fast.margin K H D st
  let wt := marginWeight K D st
  let L : ℚ := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)
  obtain ⟨y, hy, least, hlo, _, _⟩ := next_of_margin C rep hm
  have hwt : 0 < wt := Nat.mul_pos (Nat.mul_pos C.posK rep.den_pos) (Nat.sub_pos_of_lt C.scale)
  have hL : 0 < L := mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale) (by exact_mod_cast Nat.zero_lt_one.trans C.scale))
  have he : (1 - (m : ℚ) / wt) * L = weight X := margin_scale C rep hm
  have ratio : (m : ℚ) / wt ≤ (L - weight X) / L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [he]
  have labels : openMembers X ⊆ s.opens.toFinset :=
    (show s.opens.toFinset = openMembers X from rep.labels).symm.subset
  have covering (cut_min : cut ≤ y) (q : ℕ) (hq : q ∈ tips U X) (small : q ≤ cap) :
      q ∈ UniformTipBudget.highCandidates candidateKeep K H D cut s := by
    obtain ⟨rt, no⟩ := Finset.mem_filter.mp hq
    have uq := (Finset.mem_sdiff.mp rt).1
    unfold UniformTipBudget.highCandidates
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true (cut_min.trans (least q rt))⟩
    rw [HintStep.candidates_eq]
    apply PaletteGeneric.mem_candidatesWith_of_children safeCandidate C.forest rep.included rt
      (tip_allowed C uq) (hlo.trans (least q rt)) small
      (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 q uq) _ rep.remaining labels
    intro c hc hc2 hc3 divides
    by_contra absent
    have present := C.forest.s1 c hc hc2 hc3 q uq divides
    exact (no c (Finset.mem_sdiff.mpr ⟨present, absent⟩)) divides
  exact ⟨y, hy, least, guaranteed_gap_lt safeParent parentFuel C rep budget least hwt ratio
    covering value rows far kill⟩

end ZeroBudgetSlotBounds

#print axioms ZeroBudgetSlotBounds.guaranteed_gap_lt
#print axioms ZeroBudgetSlotBounds.next_before
