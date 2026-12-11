import UniformTipBudget

/-! Применение общей цены всех расходуемых делителей к ближайшему простому. -/
namespace UniformTipBudget

open Finset Erdos1052Tail Erdos1052Frontier Erdos1052Fast

def highCandidates (keep : ℕ → Bool) (K H D cut : ℕ) (s : PaletteClosed.SearchState) : List ℕ :=
  (PaletteClosed.candidatesWith keep s.opens s.budget
    (PaletteClosed.nextLo K H s) (PaletteClosed.nextCap K H D s)).filter (fun q ↦ cut ≤ q)

theorem next_before {U X : Finset ℕ} {K H D cut : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (hm : 0 < PaletteClosed.margin K H D s)
    (rows : ∀ q ∈ highCandidates candidateKeep K H D cut s, 0 < count s.opens.toFinset q →
      FilteredFirstEdge.price parentKeep fuel q ≤
        PaletteClosed.tipCharge (PaletteClosed.nextCap K H D s + 1) * count s.opens.toFinset q)
    (kill : ((s.opens.length + s.budget) * PaletteClosed.tipCharge (PaletteClosed.nextCap K H D s + 1) +
        PaletteClosed.suffixMer cut) * PaletteClosed.marginWeight K D s <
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
      q ∈ highCandidates candidateKeep K H D cut s := by
    obtain ⟨rt, no⟩ := Finset.mem_filter.mp hq
    have uq := (Finset.mem_sdiff.mp rt).1
    unfold highCandidates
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
  exact ⟨y, hy, least, guaranteed_gap_lt safeParent fuel C rep least hwt ratio covering rows kill⟩

end UniformTipBudget

#print axioms UniformTipBudget.next_before
