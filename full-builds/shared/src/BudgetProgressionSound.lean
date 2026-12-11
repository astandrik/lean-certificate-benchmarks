import BudgetProgression
import BudgetSlotBounds
import RestrictedTipProgressionSound
import K4Compatible

/-! Сохранение истинного минимума при раздельных ценах и положительном бюджете. -/
namespace BudgetProgression

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier

private theorem base_le (labels : List Nat) (c base : Nat) (rows : List (Nat × Nat)) :
    base ≤ FilteredGapNumbers.slotCap labels c base rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rcases row with ⟨q, cost⟩
    simp only [FilteredGapNumbers.slotCap]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

private theorem price_le {labels : List Nat} {rows : List (Nat × Nat)} {q cost c base : Nat}
    (mem : (q, cost) ∈ rows) (tag : PaletteClosed.tipTag labels q = some c) :
    cost ≤ FilteredGapNumbers.slotCap labels c base rows := by
  induction rows with
  | nil => cases mem
  | cons row tail ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · subst row
      simp [FilteredGapNumbers.slotCap, tag]
    · rcases row with ⟨r, value⟩
      simp only [FilteredGapNumbers.slotCap]
      split
      · exact (ih rest).trans (le_max_right _ _)
      · exact ih rest

private theorem slot_cold (table : Charges) (c : Nat) : table.cold c ≤ slot table c := by
  unfold slot
  omega

private theorem slot_hot (table : Charges) (c : Nat) : table.hot c ≤ slot table c + table.reserve := by
  unfold slot
  omega

private theorem six_dvd {q : ℕ} (odd : Odd q) (marked : 3 ∣ q + 1) : 6 ∣ q + 1 := by
  have even : 2 ∣ q + 1 := by
    obtain ⟨k, h⟩ := odd
    exact ⟨k + 1, by omega⟩
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even marked

private theorem marked_label_dvd {c q : ℕ} (prime : c.Prime) (large : 3 < c)
    (odd_c : Odd c) (odd_q : Odd q) (divides : c ∣ q + 1) (marked : 3 ∣ q + 1) : 6 * c ∣ q + 1 := by
  have h : ¬3 ∣ 2 * c := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with two | label
    · omega
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp label
      omega
  have result := (Nat.prime_three.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd
    marked (TipProgression.twice_dvd odd_c odd_q divides)
  simpa only [← Nat.mul_assoc, Nat.reduceMul] using result

theorem next_before {U X : Finset ℕ} {K H D cut : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (positive : 0 < PaletteClosed.margin K H D s)
    (kill : upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget (PaletteClosed.nextCap K H D s) cut
        (PaletteClosed.candidatesWith candidateKeep s.opens s.budget
          (PaletteClosed.nextLo K H s) (PaletteClosed.nextCap K H D s)) * PaletteClosed.marginWeight K D s <
      PaletteClosed.margin K H D s * PaletteClosed.suffixScale) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧ y < cut := by
  let st := PaletteOnlyBridge.view s
  let cap := PaletteClosed.nextCap K H D s
  let raw := PaletteClosed.candidatesWith candidateKeep s.opens s.budget (PaletteClosed.nextLo K H s) cap
  let price := FilteredFirstEdge.price parentKeep fuel
  let rows := ProgressionPruning.priceTable price cut raw
  let table := charges price s.opens s.budget cap cut raw
  let m := Erdos1052Fast.margin K H D st
  let wt := marginWeight K D st
  let L : ℚ := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)
  let scale := PaletteClosed.suffixScale
  obtain ⟨y, hy, least, hlo, _, _⟩ := next_of_margin C rep positive
  have hwt : 0 < wt := Nat.mul_pos (Nat.mul_pos C.posK rep.den_pos) (Nat.sub_pos_of_lt C.scale)
  have hL : 0 < L := mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale) (by exact_mod_cast Nat.zero_lt_one.trans C.scale))
  have he : (1 - (m : ℚ) / wt) * L = weight X := margin_scale C rep positive
  have ratio : (m : ℚ) / wt ≤ (L - weight X) / L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [he]
  have labels : openMembers X ⊆ s.opens.toFinset :=
    (show s.opens.toFinset = openMembers X from rep.labels).symm.subset
  have tail (q : ℕ) (hq : q ∈ tips U X) : q ∈ U \ X := (Finset.mem_filter.mp hq).1
  have inU (q : ℕ) (hq : q ∈ tips U X) : q ∈ U := (Finset.mem_sdiff.mp (tail q hq)).1
  have odd : ∀ q ∈ U, Odd q := fun q hq ↦ (C.forest.hP q hq).1.odd_of_ne_two (by
    have gt := (C.allow q hq).1
    omega)
  have high (cut_min : cut ≤ y) (q : ℕ) (hq : q ∈ tips U X) (small : q ≤ cap) :
      q ∈ raw.filter (fun q ↦ cut ≤ q) := by
    have uq := inU q hq
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true (cut_min.trans (least q (tail q hq)))⟩
    dsimp only [raw]
    rw [HintStep.candidates_eq]
    apply PaletteGeneric.mem_candidatesWith_of_children safeCandidate C.forest rep.included (tail q hq)
      (tip_allowed C uq) (hlo.trans (least q (tail q hq))) small
      (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 q uq) _ rep.remaining labels
    intro c hc hc2 hc3 divides
    by_contra absent
    have present := C.forest.s1 c hc hc2 hc3 q uq divides
    exact ((Finset.mem_filter.mp hq).2 c (Finset.mem_sdiff.mpr ⟨present, absent⟩)) divides
  have tagged (cut_min : cut ≤ y) (q : ℕ) (hq : q ∈ tips U X) (c : ℕ)
      (tag : PaletteClosed.tipTag s.opens q = some c) :
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q ≤
        ((slot table c + if 3 ∣ q + 1 then table.reserve else 0 : ℕ) : ℚ) / scale := by
    have cOpen : c ∈ openMembers X := rep.labels ▸ List.mem_toFinset.mpr (List.mem_of_find?_eq_some tag)
    have cU := rep.included (Finset.mem_filter.mp cOpen).1
    have primeC := (C.forest.hP c cU).1
    have primeQ := (C.forest.hP q (inU q hq)).1
    have divides : c ∣ q + 1 := by
      have divisor := List.find?_some tag
      exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divisor)
    by_cases marked : 3 ∣ q + 1
    · rw [if_pos marked]
      have hot_bound : Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q ≤
          (table.hot c : ℚ) / scale := by
        by_cases small : q ≤ cap
        · have entry : (q, price q) ∈ rows.filter (fun row ↦ isMarked row.1) := by
            apply List.mem_filter.mpr
            exact ⟨List.mem_map.mpr ⟨q, high cut_min q hq small, rfl⟩,
              beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd marked)⟩
          apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
          exact div_le_div_of_nonneg_right (by exact_mod_cast price_le entry tag) (by positivity)
        · have multiple := marked_label_dvd primeC (C.allow c cU).1
            (odd c cU) (odd q (inU q hq)) divides marked
          have stride : 0 < 6 * c := Nat.mul_pos (by decide) primeC.pos
          apply (TipProgression.deficit_le_price TipProgression.smallFactors 8 parentKeep fuel
            stride (lt_of_not_ge small) primeQ multiple).trans
          exact div_le_div_of_nonneg_right (by exact_mod_cast (base_le s.opens c (markedBase cap c)
            (rows.filter (fun row ↦ isMarked row.1)))) (by positivity)
      exact hot_bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast slot_hot table c) (by positivity))
    · rw [if_neg marked, add_zero]
      have cold_bound : Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q ≤
          (table.cold c : ℚ) / scale := by
        by_cases small : q ≤ cap
        · have entry : (q, price q) ∈ rows.filter (fun row ↦ !isMarked row.1) := by
            apply List.mem_filter.mpr
            refine ⟨List.mem_map.mpr ⟨q, high cut_min q hq small, rfl⟩, ?_⟩
            simp [isMarked]
            intro zero
            exact marked (Nat.dvd_of_mod_eq_zero zero)
          apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
          exact div_le_div_of_nonneg_right (by exact_mod_cast price_le entry tag) (by positivity)
        · have multiple := TipProgression.twice_dvd (odd c cU) (odd q (inU q hq)) divides
          have stride : 0 < 2 * c := Nat.mul_pos (by decide) primeC.pos
          apply (RestrictedTipProgression.deficit_le_price TipProgression.smallFactors 8 parentKeep fuel
            stride (lt_of_not_ge small) primeQ multiple marked).trans
          exact div_le_div_of_nonneg_right (by exact_mod_cast (base_le s.opens c (ProgressionCutReplay.base cap c)
            (rows.filter (fun row ↦ !isMarked row.1)))) (by positivity)
      exact cold_bound.trans (div_le_div_of_nonneg_right (by exact_mod_cast slot_cold table c) (by positivity))
  have free (cut_min : cut ≤ y) (q : ℕ) (hq : q ∈ tips U X)
      (none : PaletteClosed.tipTag s.opens q = none) (marked : 3 ∣ q + 1) :
      Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q ≤
        ((table.reserve + if q ∈ table.free then extra price table q else 0 : ℕ) : ℚ) / scale := by
    by_cases small : q ≤ cap
    · have included : q ∈ table.free := by
        apply List.mem_filter.mpr
        exact ⟨high cut_min q hq small, by simp [PaletteClosed.chargedMark, none, Nat.mod_eq_zero_of_dvd marked]⟩
      rw [if_pos included]
      apply (FilteredFirstEdge.deficit_le_price parentKeep fuel q).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have paid : price q ≤ table.reserve + extra price table q := by
        unfold extra
        omega
      exact_mod_cast paid
    · have multiple := six_dvd (odd q (inU q hq)) marked
      have claim := TipProgression.deficit_le_price TipProgression.smallFactors 8 parentKeep fuel
        (show 0 < 6 by decide) (lt_of_not_ge small) (C.forest.hP q (inU q hq)).1 multiple
      apply claim.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have threshold : markedBase cap 1 ≤ table.reserve := le_max_left _ _
      have paid := threshold.trans (Nat.le_add_right table.reserve (if q ∈ table.free then extra price table q else 0))
      exact_mod_cast paid
  exact ⟨y, hy, least, BudgetSlotBounds.guaranteed_gap_lt safeParent fuel C rep least hwt ratio (slot table)
    table.reserve table.free (extra price table) tagged free kill⟩

theorem invalid {s : PaletteClosed.SearchState} {candidateKeep parentKeep : Nat → Bool}
    {fuel : Nat} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep)
    (checked : closes candidateKeep parentKeep fuel 6561 4096 PaletteTiles.D s = true) :
    K4Compatible.Invalid s := by
  obtain ⟨positive, kill⟩ := conditions checked
  intro U C X rep
  obtain ⟨q, member, _, below⟩ := next_before (s := s) (cut := PaletteClosed.nextLo 6561 4096 s)
    safeCandidate safeParent fuel C rep positive kill
  obtain ⟨r, hr, least, lower, _, _⟩ := next_of_margin C rep positive
  exact (not_lt_of_ge (lower.trans (least q member))) below

end BudgetProgression

#print axioms BudgetProgression.next_before
#print axioms BudgetProgression.invalid
