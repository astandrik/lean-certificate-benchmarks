import ResidualPaletteReplay
import PaletteTiles

/-! Один шаг по предложенной границе отсечения с любым фильтром, сохраняющим разрешённые простые. -/
namespace HintStep

open Erdos1052Fast Erdos1052Tail PaletteGeneric
open PaletteTiles (D)
open PaletteOnlyBridge (view)

/-- Список проверяется с данной границей, независимо от способа её выбора. -/
abbrev nextList (keep : ℕ → Bool) (s : PaletteClosed.SearchState) (cut : ℕ) : List ℕ :=
  let lo := PaletteClosed.nextLo 6561 4096 s
  let cap := PaletteClosed.nextCap 6561 4096 D s
  let mg := PaletteClosed.margin 6561 4096 D s
  let wt := PaletteClosed.marginWeight 6561 D s
  PaletteClosed.pruneAt s.opens s.budget lo cap mg wt cut
    (PaletteClosed.candidatesWith keep s.opens s.budget lo cap)

/- Равенства для рекурсивных функций повторяют уравнения из ResidualPaletteReplay.
   Параметр keep свободен в обоих перечислителях. -/
private theorem bounded_eq (O : List ℕ) (cap : ℕ) :
    PaletteClosed.boundedFamilies O cap = boundedFamilies O cap := by
  induction O generalizing cap with
  | nil => simp only [PaletteClosed.boundedFamilies, boundedFamilies]
  | cons c cs ih =>
    simp only [PaletteClosed.boundedFamilies, boundedFamilies, ih]

private theorem doubles_eq (keep : ℕ → Bool) (z f : ℕ) :
    PaletteClosed.doubleWindowWith keep z f = doubleWindowWith keep z f := by
  induction f generalizing z with
  | zero => rfl
  | succ f ih => simp only [PaletteClosed.doubleWindowWith, doubleWindowWith, ih]

private theorem family_eq (keep : ℕ → Bool) (w lo cap : ℕ) :
    PaletteClosed.familyWindowWith keep w lo cap = familyWindowWith keep w lo cap := by
  unfold PaletteClosed.familyWindowWith familyWindowWith
  exact doubles_eq _ _ _

theorem candidates_eq (keep : ℕ → Bool) (O : List ℕ) (b lo cap : ℕ) :
    PaletteClosed.candidatesWith keep O b lo cap = candidatesWith keep O b lo cap := by
  let lim := (cap + 1) / 2
  change (PaletteClosed.boundedFamilies O lim).flatMap _ = (boundedFamilies O lim).flatMap _
  rw [bounded_eq]
  apply List.flatMap_congr
  intro d _
  apply List.flatMap_congr
  intro j _
  change (if 3^j*d ≤ lim then PaletteClosed.familyWindowWith keep (3^j*d) lo cap else []) =
    (if 3^j*d ≤ lim then familyWindowWith keep (3^j*d) lo cap else [])
  by_cases hh : 3^j*d ≤ lim
  · simp only [hh, if_true]
    exact family_eq _ _ _ _
  · simp only [hh, if_false]

private theorem slots_eq (O : List ℕ) (c base : ℕ) (ys : List ℕ) :
    PaletteClosed.slotCap O c base ys = slotCap O c base ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have tagEq : PaletteClosed.tipTag O y = tipTag O y := rfl
    have costEq : PaletteClosed.tipCharge y = tipCharge y := rfl
    by_cases hc : tipTag O y == some c
    · simp only [PaletteClosed.slotCap, slotCap, ih, tagEq, costEq, hc, if_true]
    · simp only [PaletteClosed.slotCap, slotCap, ih, tagEq, costEq, hc]

private theorem merCost_eq (c e : ℕ) : PaletteClosed.merCost c e = merCost c e := by
  by_cases h : c ≤ 2^e-1
  · simp only [PaletteClosed.merCost, merCost, h, if_true]
    rfl
  · simp only [PaletteClosed.merCost, merCost, h, if_false]

private theorem suffixMer_eq (c : ℕ) : PaletteClosed.suffixMer c = suffixMer c := by
  have he : PaletteClosed.merCost c = merCost c := funext (merCost_eq c)
  simp only [PaletteClosed.suffixMer, suffixMer, he]
  rfl

private theorem suffixUpper_eq (O : List ℕ) (b cap cut : ℕ) (ys : List ℕ) :
    PaletteClosed.suffixUpper O b cap cut ys = suffixUpper O b cap cut ys := by
  simp only [PaletteClosed.suffixUpper, suffixUpper, slots_eq, suffixMer_eq]
  rfl

theorem prune_eq (O : List ℕ) (b lo cap mg wt cut : ℕ) (ys : List ℕ) :
    PaletteClosed.pruneAt O b lo cap mg wt cut ys = pruneAt O b lo cap mg wt cut ys := by
  let high := ys.filter (fun y ↦ cut ≤ y)
  have scaleEq : PaletteClosed.suffixScale = suffixScale := rfl
  change (if PaletteClosed.suffixUpper O b cap cut high * wt < mg * PaletteClosed.suffixScale then _ else _) =
    (if suffixUpper O b cap cut high * wt < mg * suffixScale then _ else _)
  rw [suffixUpper_eq, scaleEq]

private theorem min_mem_semantic {U X : Finset ℕ} {K H D : ℕ} {st : SearchState} {keep : ℕ → Bool}
    (C : Problem U K H D) (h : Represents U X st) (hm : 0 < margin K H D st)
    (hkeep : PrimeFilter keep) (cut : ℕ) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧
      y ∈ pruneAt st.opens st.budget (nextLo K H st) (nextCap K H D st) (margin K H D st)
        (marginWeight K D st) cut (candidatesWith keep st.opens st.budget (nextLo K H st) (nextCap K H D st)) := by
  obtain ⟨y,hy,least,hlo,hcap,_⟩ := next_of_margin C h hm
  have hwt : 0 < marginWeight K D st :=
    Nat.mul_pos (Nat.mul_pos C.posK h.den_pos) (Nat.sub_pos_of_lt C.scale)
  let L : ℚ := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
  have hL : 0 < L := mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale) (by exact_mod_cast (Nat.zero_lt_one.trans C.scale)))
  have scaled : (1 - (margin K H D st:ℚ)/marginWeight K D st)*L = weight X := margin_scale C h hm
  have ratio : (margin K H D st:ℚ)/marginWeight K D st ≤ (L-weight X)/L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [scaled]
  exact ⟨y,hy,least,min_mem_pruneAtWith (cut:=cut) hkeep C h hy least hlo hcap hwt ratio⟩

theorem exists_next {U X : Finset ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U 6561 4096 D) (h : Represents U X (view s))
    (hm : PaletteClosed.margin 6561 4096 D s ≠ 0) (hkeep : PaletteGeneric.PrimeFilter keep) (cut : ℕ) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∈ nextList keep s cut := by
  obtain ⟨y,hy,least,mem⟩ := min_mem_semantic C h (Nat.pos_of_ne_zero hm) hkeep cut
  refine ⟨y,hy,least,?_⟩
  unfold nextList
  rw [prune_eq, candidates_eq]
  exact mem

theorem impossible_of_empty {U : Finset ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U 6561 4096 D) (hm : PaletteClosed.margin 6561 4096 D s ≠ 0)
    (hkeep : PrimeFilter keep) (cut : ℕ) (empty : nextList keep s cut = []) : Impossible U (view s) := by
  intro X h
  obtain ⟨y, _, _, mem⟩ := exists_next C h hm hkeep cut
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem impossible_of_no_candidates {U : Finset ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U 6561 4096 D) (hm : PaletteClosed.margin 6561 4096 D s ≠ 0)
    (hkeep : PrimeFilter keep)
    (empty : PaletteClosed.candidatesWith keep s.opens s.budget (PaletteClosed.nextLo 6561 4096 s)
      (PaletteClosed.nextCap 6561 4096 D s) = []) : Impossible U (view s) := by
  apply impossible_of_empty C hm hkeep 0
  simp [nextList, empty, PaletteClosed.pruneAt]

theorem impossible_of_cap_lt_lo {U : Finset ℕ} {s : PaletteClosed.SearchState}
    (C : Problem U 6561 4096 D) (hm : PaletteClosed.margin 6561 4096 D s ≠ 0)
    (hc : PaletteClosed.nextCap 6561 4096 D s < PaletteClosed.nextLo 6561 4096 s) :
    Impossible U (view s) := by
  intro X h
  obtain ⟨_,_,_,low,high,_⟩ := next_of_margin C h (Nat.pos_of_ne_zero hm)
  exact (Nat.not_lt_of_ge (low.trans high)) hc

end HintStep

#print axioms HintStep.exists_next
#print axioms HintStep.impossible_of_empty
#print axioms HintStep.impossible_of_no_candidates
#print axioms HintStep.impossible_of_cap_lt_lo
