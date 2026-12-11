import PruneClasses

/-! Звуковость отсечения для минимального возможного нового простого. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail Erdos1052Frontier

theorem tip_allowed {U : Finset ℕ} {K H D r : ℕ}
    (C : Problem U K H D) (hr : r ∈ U) : r ∉ forbidden := by
  have gt := (C.allow r hr).1
  have ban := (C.allow r hr).2
  simp [forbidden] at ban ⊢
  omega

theorem pure_of_no_label {U X : Finset ℕ} {K H D y : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) (hy : y ∈ tips U X)
    (none : tipTag s.opens y = Option.none) (no3 : ¬3 ∣ y+1) :
    ∃ e : ℕ, y+1=2^e := by
  have hyU := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
  obtain ⟨i,j,T,_,_,sub,eq⟩ := tip_factors C.forest h.included hy
    (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 y hyU) h.remaining
  have notFound := List.find?_eq_none.mp none
  have empty : T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hO := sub hc
    rw [← h.labels,List.mem_toFinset] at hO
    have hd : c ∣ y+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hc) _
    exact notFound c hO (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  rw [empty,Finset.prod_empty,mul_one] at eq
  have zero : j = 0 := by
    by_contra hn
    apply no3
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 hn) _
  simpa [zero] using (show ∃ e, y+1=2^e*3^j from ⟨i,eq⟩)

theorem target_deficit {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) :
    let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
    (L-weight X)/L ≤ ∑ t ∈ tips U X, (2:ℚ)/((t:ℚ)+1) := by
  dsimp only
  apply forest_deficit C.forest (fun r hr ↦ by have := (C.allow r hr).1; omega)
  · exact (weight_pos C.forest h.included).le
  · have hK : (0:ℚ) < K := by exact_mod_cast C.posK
    have hH : (0:ℚ) < H := by exact_mod_cast C.posH
    have hD := C.scale
    have hDp : (0:ℚ) < D := by exact_mod_cast (show 0<D by omega)
    have hDm : (0:ℚ)<((D-1:ℕ):ℚ) := by exact_mod_cast (show 0<D-1 by omega)
    positivity
  · apply C.lower.trans
    have eq := Finset.prod_sdiff (f:=fun r : ℕ ↦ (((r:ℚ)+1)/r)) h.included
    have tail : (∏ r ∈ U \ X, (((r:ℚ)+1)/r)) = ∏ r ∈ U \ X, (1+1/(r:ℚ)) := by
      apply Finset.prod_congr rfl
      intro r hr
      have hp : (r:ℚ)≠0 := by exact_mod_cast (C.forest.hP r (Finset.mem_sdiff.mp hr).1).1.ne_zero
      field_simp
    unfold weight
    rw [← eq,tail,mul_comm]

theorem guaranteed_prune_lt {U X : Finset ℕ} {K H D y lo cap cut margin wt : ℕ}
    {s : SearchState} (C : Problem U K H D) (h : Represents U X s)
    (_hy : y ∈ U \ X) (least : ∀ r ∈ U \ X, y ≤ r) (hlo : lo ≤ y) (hwt : 0 < wt)
    (hgap : let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
      (margin:ℚ)/wt ≤ (L-weight X)/L)
    (kill : let all := fastCandidates s.opens s.budget lo cap
      suffixUpper s.opens s.budget cap cut (all.filter (fun z ↦ cut ≤ z)) * wt <
        margin * suffixScale) : y < cut := by
  classical
  by_contra hn
  have hcy : cut ≤ y := le_of_not_gt hn
  let high := (fastCandidates s.opens s.budget lo cap).filter (fun z ↦ cut ≤ z)
  let T := tips U X
  let A := T.filter (fun r ↦ (tipTag s.opens r).isSome)
  let J := T \ A
  let B := J.filter (fun r ↦ 3 ∣ r+1)
  let M := J \ B
  let f := fun r : ℕ ↦ (2:ℚ)/((r:ℚ)+1)
  let base := tipCharge (cap+1)
  let tau := markThreshold s.opens s.budget base high
  have TQ : T ⊆ U \ X := Finset.filter_subset _ _
  have TU : T ⊆ U := fun r h ↦ (Finset.mem_sdiff.mp (TQ h)).1
  have AT : A ⊆ T := Finset.filter_subset _ _
  have JT : J ⊆ T := Finset.sdiff_subset
  have BJ : B ⊆ J := Finset.filter_subset _ _
  have MJ : M ⊆ J := Finset.sdiff_subset
  have h3 : ∀ r ∈ U, r ≠ 3 := fun r hr ↦ by have := (C.allow r hr).1; omega
  have known (r : ℕ) (hr : r ∈ T) (rcap : r ≤ cap) : r ∈ high := by
    have qr := TQ hr
    have no := (Finset.mem_filter.mp hr).2
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (hcy.trans (least r qr))⟩
    apply mem_fastCandidates_of_children C.forest h.included qr (tip_allowed C (TU hr))
      (hlo.trans (least r qr)) rcap (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 r (TU hr)) _
      h.remaining (by rw [h.labels])
    intro c hc hc2 hc3 div
    by_contra out
    have cm := C.forest.s1 c hc hc2 hc3 r (TU hr) div
    exact no c (Finset.mem_sdiff.mpr ⟨cm,out⟩) div
  have jnone (r : ℕ) (hr : r ∈ J) : tipTag s.opens r = none := by
    cases eq : tipTag s.opens r with
    | none => rfl
    | some c =>
      exact ((Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨JT hr,by simp [eq]⟩)).elim
  have ar := charge_open_class (A:=A) (cap:=cap) (high:=high) C.forest h3 h.included
    (AT.trans TU) h.labels (fun r hr ↦ (Finset.mem_filter.mp hr).2)
    (fun r hr ↦ known r (AT hr))
  have cardB := marked_card_le ((BJ.trans JT).trans TQ)
    (fun r (hr : r ∈ B) ↦ (Finset.mem_filter.mp hr).2) h.remaining
  have br := charge_mark_class (M:=B) (O:=s.opens) (high:=high) (cap:=cap) (tau:=tau)
    cardB (le_max_left _ _) (fun r hr ↦ by
      simp [chargedMark,jnone r (BJ hr),Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hr).2])
    (fun r hr ↦ known r (JT (BJ hr)))
  have mr := charge_mer_class (M:=M) (cut:=cut)
    (fun r hr ↦ (C.forest.hP r (TU (JT (MJ hr)))).1)
    (fun r hr ↦ tip_allowed C (TU (JT (MJ hr))))
    (fun r hr ↦ hcy.trans (least r (TQ (JT (MJ hr)))))
    (fun r hr ↦ pure_of_no_label C h (JT (MJ hr)) (jnone r (MJ hr)) (fun hd ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨MJ hr,hd⟩)))
  have eqTJ : ∑ r ∈ J, f r + ∑ r ∈ A, f r = ∑ r ∈ T, f r := by
    exact Finset.sum_sdiff AT
  have eqJM : ∑ r ∈ M, f r + ∑ r ∈ B, f r = ∑ r ∈ J, f r := by
    exact Finset.sum_sdiff BJ
  have total : ∑ r ∈ T, f r ≤ (suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale := by
    change ∑ r ∈ A, f r ≤ _ at ar
    change ∑ r ∈ B, f r ≤ _ at br
    change ∑ r ∈ M, f r ≤ _ at mr
    change _ ≤ (((s.opens.map (fun c ↦ slotCap s.opens c base high)).sum + s.budget*tau +
        (high.map (markExcess s.opens tau)).sum + suffixMer cut : ℕ):ℚ)/suffixScale
    simp only [Nat.cast_add,add_div] at br ⊢
    linarith only [ar,br,mr,eqTJ,eqJM]
  have wk : (suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale < (margin:ℚ)/wt := by
    apply (div_lt_div_iff₀ (by exact_mod_cast suffixScale_pos) (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (hgap.trans ((target_deficit C h).trans total))) wk

theorem min_mem_pruneAt {U X : Finset ℕ} {K H D y lo cap cut margin wt : ℕ}
    {s : SearchState} (C : Problem U K H D) (h : Represents U X s)
    (hy : y ∈ U \ X) (least : ∀ r ∈ U \ X, y ≤ r) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hwt : 0 < wt) (hgap : let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
      (margin:ℚ)/wt ≤ (L-weight X)/L) :
    y ∈ pruneAt s.opens s.budget lo cap margin wt cut
      (fastCandidates s.opens s.budget lo cap) := by
  have inU := (Finset.mem_sdiff.mp hy).1
  have hy' := min_mem_fastCandidates C.forest h.included hy least (tip_allowed C inU) hlo hcap
    (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 y inU) h.remaining (by rw [h.labels])
  let xs := fastCandidates s.opens s.budget lo cap
  let high := xs.filter (fun z ↦ cut ≤ z)
  change y ∈ (if suffixUpper s.opens s.budget cap cut high * wt < margin * suffixScale then
    xs.filter (fun z ↦ z < cut) else xs)
  split
  next hk =>
    exact List.mem_filter.mpr ⟨hy',decide_eq_true (guaranteed_prune_lt C h hy least hlo hwt hgap hk)⟩
  next => exact hy'

end Erdos1052Fast

#print axioms Erdos1052Fast.min_mem_pruneAt
