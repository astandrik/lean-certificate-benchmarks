import ProgressionCutReplay
import ZeroBudgetSlotBounds
import RestrictedTipProgressionSound
import FilteredGapReplaySound

/-! Принятый порог сохраняет истинный следующий минимум. -/
namespace ProgressionCutReplay

open Finset Erdos1052Fast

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

private theorem ordinary_next {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (positive : 0 < PaletteClosed.margin K H D s) (cut : Option ℕ) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧
      y ∈ GuidedGapReplay.labels candidateKeep parentKeep fuel K H D s cut := by
  cases cut with
  | some q => exact FilteredGapSound.step_with_cut (cut := q) safeCandidate safeParent fuel C rep positive
  | none =>
    obtain ⟨q, hq, least, member⟩ :=
      FilteredGapSound.step_with_cut (cut := 0) safeCandidate safeParent fuel C rep positive
    refine ⟨q, hq, least, ?_⟩
    simp only [FilteredGapNumbers.pruneAt] at member
    split at member
    · exact List.mem_of_mem_filter member
    · exact member

theorem next {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (positive : 0 < PaletteClosed.margin K H D s) {mode : Mode} {qs : List ℕ}
    (selected : choices candidateKeep parentKeep fuel K H D s mode = some qs) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧ y ∈ qs := by
  cases mode with
  | ordinary cut =>
    change some (GuidedGapReplay.labels candidateKeep parentKeep fuel K H D s cut) = some qs at selected
    obtain rfl := Option.some.inj selected
    exact ordinary_next safeCandidate safeParent fuel C rep positive cut
  | progression cut =>
    let cap := PaletteClosed.nextCap K H D s
    let raw := PaletteClosed.candidatesWith candidateKeep s.opens s.budget (PaletteClosed.nextLo K H s) cap
    let values := FilteredFirstEdge.price parentKeep fuel
    let high := UniformTipBudget.highCandidates candidateKeep K H D cut s
    let rows := high.map (fun q ↦ (q, values q))
    let price := fun c ↦ FilteredGapNumbers.slotCap s.opens c (base cap c) rows
    change (if s.budget = 0 ∧ upper values s.opens cap cut raw * PaletteClosed.marginWeight K D s <
        PaletteClosed.margin K H D s * PaletteClosed.suffixScale
      then some (raw.filter (fun q ↦ q < cut)) else none) = some qs at selected
    split at selected
    next accepted =>
      obtain rfl := Option.some.inj selected
      have near : ∀ q ∈ high, ∀ c, PaletteClosed.tipTag s.opens q = some c → values q ≤ price c := by
        intro q mem c tag
        exact price_le (List.mem_map.mpr ⟨q, mem, rfl⟩) tag
      have odd : ∀ q ∈ U, Odd q := fun q hq ↦ (C.forest.hP q hq).1.odd_of_ne_two (by
        have gt := (C.allow q hq).1
        omega)
      have far : ∀ q ∈ U \ X, ∀ c ∈ s.opens, c ∣ q + 1 → cap < q →
          Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor parentKeep fuel q) q ≤
            (price c : ℚ) / PaletteClosed.suffixScale := by
        intro q mem c listed divides beyond
        have cOpen : c ∈ Erdos1052Tail.openMembers X := rep.labels ▸ List.mem_toFinset.mpr listed
        have cU := rep.included (Finset.mem_filter.mp cOpen).1
        have qU := (Finset.mem_sdiff.mp mem).1
        have stride : 0 < 2 * c := Nat.mul_pos (by decide) (C.forest.hP c cU).1.pos
        have multiple := TipProgression.twice_dvd (odd c cU) (odd q qU) divides
        have unmarked := ZeroBudgetSlotBounds.unmarked rep accepted.1 mem
        apply (RestrictedTipProgression.deficit_le_price TipProgression.smallFactors 8
          parentKeep fuel stride beyond (C.forest.hP q qU).1 multiple unmarked).trans
        exact div_le_div_of_nonneg_right (by exact_mod_cast base_le s.opens c (base cap c) rows) (by positivity)
      obtain ⟨y, hy, least_y, below⟩ := ZeroBudgetSlotBounds.next_before safeCandidate safeParent fuel
        C rep accepted.1 positive price near far accepted.2
      obtain ⟨q, hq, least_q, in_raw⟩ := ordinary_next safeCandidate safeParent fuel C rep positive none
      have same : q = y := le_antisymm (least_q y hy) (least_y q hq)
      have qbelow : q < cut := by simpa only [same] using below
      exact ⟨q, hq, least_q, List.mem_filter.mpr ⟨in_raw, decide_eq_true qbelow⟩⟩
    next => cases selected

theorem impossible {U : Finset ℕ} {bounds : List PaletteClosed.SearchState}
    {s : PaletteClosed.SearchState} {candidateKeep parentKeep : ℕ → Bool} {parentFuel : ℕ}
    (C : Problem U 6561 4096 PaletteTiles.D)
    (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep) (safeParent : PaletteGeneric.PrimeFilter parentKeep)
    (known : K4Compatible.AllInvalid bounds)
    (done : Closed bounds candidateKeep parentKeep parentFuel 6561 4096 PaletteTiles.D s) :
    Impossible U (PaletteOnlyBridge.view s) := by
  induction done with
  | known state member => exact known state member C
  | node state mode qs positive selected _ ih =>
    intro X rep
    obtain ⟨q, hq, least, child⟩ :=
      next safeCandidate safeParent parentFuel C rep (Nat.pos_of_ne_zero positive) selected
    exact ih q child (insert q X) (push_represents C.forest rep hq least)

end ProgressionCutReplay

#print axioms ProgressionCutReplay.next
#print axioms ProgressionCutReplay.impossible
