import H2OriginalLocal
import ForceWindow

/-! Перенос штатного сертификата на то же исходное множество простых до удаления большого q. -/

namespace H2OriginalOfInvalid

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Window

theorem exclude {s : PaletteClosed.SearchState} {H : ℕ} {Y : Finset ℕ}
    (small : H ≤ 2^128) (lowerBound : s.lo = H + 1) (labels : s.opens.toFinset = openMembers Y)
    (charged : 6 ≤ s.budget + ∑ r ∈ Y, (r+1).factorization 3)
    (positive : 0 < s.den) (ratio : weight Y = (s.num : ℚ) / s.den)
    (rejected : K4Compatible.Invalid s) : H2OriginalLocal.Exclusion H Y := by
  intro p prime _ residue far T allowed balance fixed
  obtain ⟨q, _, _, _, large, window, _⟩ :=
    Force31Result.far_window_with_31 prime far residue allowed balance
  let U := T.erase q
  have original : U.filter (· ≤ H) = Y := by
    rw [← fixed]
    ext r
    simp only [U, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, member⟩, le⟩
      exact ⟨member, le⟩
    · rintro ⟨member, le⟩
      exact ⟨⟨by omega, member⟩, le⟩
  have sub : Y ⊆ U := original ▸ filter_subset _ _
  obtain ⟨problem, total⟩ := problem_of_window window
  apply rejected problem Y
  refine ⟨sub, ?_, ?_, labels, ?_, positive, ratio⟩
  · intro r hr
    change r < s.lo
    rw [lowerBound]
    exact Nat.lt_succ_of_le (mem_filter.mp (original ▸ hr : r ∈ U.filter (· ≤ H))).2
  · intro r hr
    obtain ⟨member, absent⟩ := mem_sdiff.mp hr
    change s.lo ≤ r
    rw [lowerBound]
    by_contra! less
    exact absent (original ▸ mem_filter.mpr ⟨member, by omega⟩)
  · change ∑ r ∈ U, (r+1).factorization 3 ≤ 6 at total
    change ∑ r ∈ U \ Y, (r+1).factorization 3 ≤ s.budget
    have joined := sum_sdiff (f := fun r : ℕ ↦ (r+1).factorization 3) sub
    omega

end H2OriginalOfInvalid

#print axioms H2OriginalOfInvalid.exclude
