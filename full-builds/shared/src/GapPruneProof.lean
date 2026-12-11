import GapTipArithmetic
import HintStep

/-! Верхняя граница для известных и дальних начал путей. -/

namespace Erdos1052FirstEdge

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier

private theorem slot_base (O : List ℕ) (c base : ℕ) (ys : List ℕ) :
    base ≤ EarlyGapNumbers.slotCap O c base ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [EarlyGapNumbers.slotCap]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

private theorem slot_price {O ys : List ℕ} {y key base : ℕ} (mem : y ∈ ys)
    (tag : tipTag O y = some key) : EarlyGapNumbers.price y ≤ EarlyGapNumbers.slotCap O key base ys := by
  induction ys with
  | nil => simp at mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · have tag' : PaletteClosed.tipTag O y = some key := tag
      simp [EarlyGapNumbers.slotCap,tag']
    · simp only [EarlyGapNumbers.slotCap]
      split
      · exact (ih h).trans (le_max_right _ _)
      · exact ih h

private theorem open_charge {P X A : Finset ℕ} {O high : List ℕ} {cap : ℕ}
    (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3) (hX : X ⊆ P) (hA : A ⊆ P)
    (labels : O.toFinset = openMembers X)
    (tag : ∀ y ∈ A, (tipTag O y).isSome)
    (within : ∀ y ∈ A, y ≤ cap → y ∈ high) :
    ∑ y ∈ A, tipDeficit y ≤
      ((O.map (fun c ↦ EarlyGapNumbers.slotCap O c (tipCharge (cap+1)) high)).sum:ℚ)/suffixScale := by
  classical
  let key := fun y ↦ (tipTag O y).getD 0
  have hk (y : ℕ) (hy : y ∈ A) : tipTag O y = some (key y) := by
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (tag y hy)
    simp [key,hc]
  have km (y : ℕ) (hy : y ∈ A) : key y ∈ O := List.mem_of_find?_eq_some (hk y hy)
  have kd (y : ℕ) (hy : y ∈ A) : key y ∣ y+1 := by
    have found := List.find?_some (hk y hy)
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp found)
  have inj := open_charge_injective C h3 hX hA key (fun y hy ↦ by
    rw [←labels]; exact List.mem_toFinset.mpr (km y hy)) kd
  let val := fun c ↦ EarlyGapNumbers.slotCap O c (tipCharge (cap+1)) high
  have bound (y : ℕ) (hy : y ∈ A) : tipDeficit y ≤ (val (key y):ℚ)/suffixScale := by
    by_cases hh : y ≤ cap
    · apply (tipDeficit_le_price y).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast slot_price (within y hy hh) (hk y hy)
    · apply ((tipDeficit_le_default y).trans (far_charge_le (lt_of_not_ge hh))).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast slot_base O (key y) (tipCharge (cap+1)) high
  have total := assigned_sum_le A O.toFinset key tipDeficit
    (fun c ↦ (val c:ℚ)/suffixScale) (fun y hy ↦ List.mem_toFinset.mpr (km y hy))
    inj bound (fun c _ ↦ by positivity)
  exact total.trans (scaled_list_major (f:=val) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))

private theorem marked_charge {M : Finset ℕ} {O high : List ℕ} {b cap tau : ℕ}
    (hb : M.card ≤ b) (base : tipCharge (cap+1) ≤ tau)
    (tag : ∀ y ∈ M, chargedMark O y = true) (within : ∀ y ∈ M, y ≤ cap → y ∈ high) :
    ∑ y ∈ M, tipDeficit y ≤
      ((b*tau + (high.map (EarlyGapNumbers.markExcess O tau)).sum : ℕ):ℚ)/suffixScale := by
  classical
  let excess := EarlyGapNumbers.markExcess O tau
  let fixed := (tau:ℚ)/suffixScale
  have one (y : ℕ) (hy : y ∈ M) : tipDeficit y ≤
      fixed + (if y ∈ high then (excess y:ℚ)/suffixScale else 0) := by
    by_cases hh : y ∈ high
    · rw [if_pos hh]
      change _ ≤ (tau:ℚ)/suffixScale + (excess y:ℚ)/suffixScale
      rw [←add_div]
      apply (tipDeficit_le_price y).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have tag' : PaletteClosed.chargedMark O y = true := tag y hy
      have enough : EarlyGapNumbers.price y ≤ tau + excess y := by
        simp only [excess, EarlyGapNumbers.markExcess, tag',if_true]
        omega
      exact_mod_cast enough
    · rw [if_neg hh,add_zero]
      have far : cap < y := lt_of_not_ge (fun h ↦ hh (within y hy h))
      exact ((tipDeficit_le_default y).trans (far_charge_le far)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast base) (by positivity))
  have exc : (∑ y ∈ M, if y ∈ high then (excess y:ℚ)/suffixScale else 0) ≤
      ((high.map excess).sum:ℚ)/suffixScale := by
    rw [←Finset.sum_filter]
    apply scaled_list_major
    · intro y hy
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    · exact fun _ _ ↦ le_rfl
  have fx : (∑ _ ∈ M, fixed) ≤ ((b*tau:ℕ):ℚ)/suffixScale := by
    have fixed_nonneg : 0 ≤ fixed := by dsimp [fixed]; positivity
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]
    calc
      (M.card:ℚ)*fixed ≤ (b:ℚ)*fixed := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) fixed_nonneg
      _ = _ := by dsimp [fixed]; ring
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib] at sum
  rw [Nat.cast_add,add_div]
  exact sum.trans (add_le_add fx exc)

theorem guaranteed_gap_lt {U X : Finset ℕ} {K H D y cut cap m w : ℕ} {s : SearchState} {high : List ℕ}
    (C : Problem U K H D) (h : Represents U X s)
    (hmin : ∀ r ∈ U \ X, y ≤ r) (hwt : 0 < w)
    (hgap : let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D); (m:ℚ)/w ≤ (L-weight X)/L)
    (cover : cut ≤ y → ∀ r ∈ tips U X, r ≤ cap → r ∈ high)
    (kill : EarlyGapNumbers.suffixUpper s.opens s.budget cap cut high * w <
      m*PaletteClosed.suffixScale) : y < cut := by
  classical
  by_contra! not
  let F := tips U X
  let A := F.filter (fun r ↦ (tipTag s.opens r).isSome)
  let J := F \ A
  let B := J.filter (fun r ↦ 3 ∣ r+1)
  let M := J \ B
  have tail : F ⊆ U \ X := Finset.filter_subset _ _
  have sub : F ⊆ U := fun r inF ↦ (Finset.mem_sdiff.mp (tail inF)).1
  have subA : A ⊆ F := Finset.filter_subset _ _
  have subJ : J ⊆ F := Finset.sdiff_subset
  have subB : B ⊆ J := Finset.filter_subset _ _
  have subM : M ⊆ J := Finset.sdiff_subset
  have h3 : ∀ c ∈ U, c ≠ 3 := fun c hc ↦ by have gt := (C.allow c hc).1; omega
  have known (r : ℕ) (hr : r ∈ F) (small : r ≤ cap) : r ∈ high := cover not r hr small
  have no_label (r : ℕ) (hr : r ∈ J) : tipTag s.opens r = none := by
    cases eq : tipTag s.opens r with
    | none => rfl
    | some c => exact ((Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨subJ hr,by simp [eq]⟩)).elim
  let base := tipCharge (cap+1)
  let tau := EarlyGapNumbers.markThreshold s.opens s.budget base high
  have a := open_charge (A:=A) (cap:=cap) (high:=high) C.forest h3 h.included
    (subA.trans sub) h.labels (fun r hr ↦ (Finset.mem_filter.mp hr).2) (fun r hr ↦ known r (subA hr))
  have capB := marked_card_le ((subB.trans subJ).trans tail)
    (fun r (hr : r ∈ B) ↦ (Finset.mem_filter.mp hr).2) h.remaining
  have b := marked_charge (M:=B) (O:=s.opens) (cap:=cap) (high:=high) (tau:=tau)
    capB (le_max_left _ _) (fun r hr ↦ by
      simp [chargedMark,no_label r (subB hr),Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hr).2])
    (fun r hr ↦ known r (subJ (subB hr)))
  have mer := charge_mer_class (M:=M) (cut:=cut)
    (fun r hr ↦ (C.forest.hP r (sub (subJ (subM hr)))).1)
    (fun r hr ↦ tip_allowed C (sub (subJ (subM hr))))
    (fun r hr ↦ not.trans (hmin r (tail (subJ (subM hr)))))
    (fun r hr ↦ pure_of_no_label C h (subJ (subM hr)) (no_label r (subM hr)) (fun hd ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨subM hr,hd⟩)))
  have c : ∑ r ∈ M, tipDeficit r ≤ (suffixMer cut:ℚ)/suffixScale :=
    (Finset.sum_le_sum (s:=M) (fun r _ ↦ tipDeficit_le_default r)).trans mer
  have split1 : ∑ r ∈ J, tipDeficit r + ∑ r ∈ A, tipDeficit r = ∑ r ∈ F, tipDeficit r :=
    Finset.sum_sdiff subA
  have split2 : ∑ r ∈ M, tipDeficit r + ∑ r ∈ B, tipDeficit r = ∑ r ∈ J, tipDeficit r :=
    Finset.sum_sdiff subB
  have sum : ∑ r ∈ F, tipDeficit r ≤
      (EarlyGapNumbers.suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale := by
    change _ ≤ (((s.opens.map (fun c ↦ EarlyGapNumbers.slotCap s.opens c base high)).sum +
      s.budget*tau + (high.map (EarlyGapNumbers.markExcess s.opens tau)).sum + suffixMer cut:ℕ):ℚ)/suffixScale
    simp only [Nat.cast_add,add_div] at b ⊢
    linarith only [a,b,c,split1,split2]
  have tooSmall : (EarlyGapNumbers.suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale <
      (m:ℚ)/w := by
    apply (div_lt_div_iff₀ (by exact_mod_cast suffixScale_pos) (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (hgap.trans ((stronger_target_deficit C h).trans sum))) tooSmall

theorem step_with_cut {U X : Finset ℕ} {K H D cut : ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U K H D) (h : Represents U X (PaletteOnlyBridge.view s))
    (hm : 0 < PaletteClosed.margin K H D s) (hkeep : PaletteGeneric.PrimeFilter keep) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧
      y ∈ EarlyGapNumbers.pruneAt s.opens s.budget (PaletteClosed.nextLo K H s)
        (PaletteClosed.nextCap K H D s) (PaletteClosed.margin K H D s)
        (PaletteClosed.marginWeight K D s) cut
        (PaletteClosed.candidatesWith keep s.opens s.budget
          (PaletteClosed.nextLo K H s) (PaletteClosed.nextCap K H D s)) := by
  let st := PaletteOnlyBridge.view s
  let lo := nextLo K H st
  let cap := nextCap K H D st
  let margin := Erdos1052Fast.margin K H D st
  let wt := marginWeight K D st
  let L : ℚ := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
  let xs := PaletteClosed.candidatesWith keep s.opens s.budget lo cap
  let high := xs.filter (fun y ↦ cut ≤ y)
  obtain ⟨y,hy,least,hlo,hcap,_⟩ := next_of_margin C h hm
  have hwt : 0 < wt :=
    Nat.mul_pos (Nat.mul_pos C.posK h.den_pos) (Nat.sub_pos_of_lt C.scale)
  have hL : 0 < L := mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale) (by exact_mod_cast Nat.zero_lt_one.trans C.scale))
  have he : (1-(margin:ℚ)/wt)*L = weight X := margin_scale C h hm
  have ratio : (margin:ℚ)/wt ≤ (L-weight X)/L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [he]
  have uy := (Finset.mem_sdiff.mp hy).1
  have labels : openMembers X ⊆ s.opens.toFinset :=
    (show s.opens.toFinset = openMembers X from h.labels).symm.subset
  have hy' : y ∈ xs := by
    dsimp [xs]
    rw [HintStep.candidates_eq]
    exact PaletteGeneric.min_mem_candidatesWith hkeep C.forest h.included hy least (tip_allowed C uy)
      hlo hcap (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 y uy) h.remaining labels
  have covering (cut_min : cut ≤ y) (r : ℕ) (hr : r ∈ tips U X) (small : r ≤ cap) : r ∈ high := by
    obtain ⟨rt,no⟩ := Finset.mem_filter.mp hr
    have ur := (Finset.mem_sdiff.mp rt).1
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (cut_min.trans (least r rt))⟩
    dsimp [xs]
    rw [HintStep.candidates_eq]
    apply PaletteGeneric.mem_candidatesWith_of_children hkeep C.forest h.included rt (tip_allowed C ur)
      (hlo.trans (least r rt)) small (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 r ur) _ h.remaining labels
    intro c hc hc2 hc3 d
    by_contra hxc
    have mem := C.forest.s1 c hc hc2 hc3 r ur d
    exact (no c (Finset.mem_sdiff.mpr ⟨mem,hxc⟩)) d
  refine ⟨y,hy,least,?_⟩
  change y ∈ (if EarlyGapNumbers.suffixUpper s.opens s.budget cap cut high * wt <
    margin * PaletteClosed.suffixScale then xs.filter (fun z ↦ z < cut) else xs)
  split
  next kill =>
    exact List.mem_filter.mpr ⟨hy',decide_eq_true (guaranteed_gap_lt C h least hwt ratio covering kill)⟩
  next => exact hy'

theorem step {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U K H D) (h : Represents U X (PaletteOnlyBridge.view s))
    (hm : 0 < PaletteClosed.margin K H D s) (hkeep : PaletteGeneric.PrimeFilter keep) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∈ EarlyGapNumbers.childrenWith keep K H D s := by
  unfold EarlyGapNumbers.childrenWith
  exact step_with_cut C h hm hkeep

end Erdos1052FirstEdge

#print axioms Erdos1052FirstEdge.step
