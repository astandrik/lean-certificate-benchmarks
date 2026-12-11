import PruneNumeric

/-! Покрытие неизвестных терминалов тремя вычисляемыми оценками. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail Erdos1052Frontier

theorem charge_open_class {P X A : Finset ℕ} {O high : List ℕ} {cap : ℕ}
    (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3) (hX : X ⊆ P) (hA : A ⊆ P)
    (labels : O.toFinset = openMembers X)
    (tag : ∀ y ∈ A, (tipTag O y).isSome)
    (within : ∀ y ∈ A, y ≤ cap → y ∈ high) :
    ∑ y ∈ A, (2:ℚ)/((y:ℚ)+1) ≤
      ((O.map (fun c ↦ slotCap O c (tipCharge (cap+1)) high)).sum:ℚ)/suffixScale := by
  classical
  let key := fun y ↦ (tipTag O y).getD 0
  have hk (y : ℕ) (hy : y ∈ A) : tipTag O y = some (key y) := by
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (tag y hy)
    simp [key,hc]
  have km : ∀ y ∈ A, key y ∈ O := fun y hy ↦ List.mem_of_find?_eq_some (hk y hy)
  have kd : ∀ y ∈ A, key y ∣ y+1 := by
    intro y hy
    have h := List.find?_some (hk y hy)
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
  have inj := open_charge_injective C h3 hX hA key (fun y hy ↦ by
    rw [← labels]; exact List.mem_toFinset.mpr (km y hy)) kd
  let val := fun c ↦ slotCap O c (tipCharge (cap+1)) high
  have bound (y : ℕ) (hy : y ∈ A) : (2:ℚ)/((y:ℚ)+1) ≤ (val (key y):ℚ)/suffixScale := by
    by_cases hh : y ≤ cap
    · apply (charge_le y).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast charge_le_slot (within y hy hh) (hk y hy)
    · apply (far_charge_le (lt_of_not_ge hh)).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast base_le_slot O (key y) (tipCharge (cap+1)) high
  have ar := assigned_sum_le A O.toFinset key (fun y ↦ (2:ℚ)/((y:ℚ)+1))
    (fun c ↦ (val c:ℚ)/suffixScale) (fun y hy ↦ List.mem_toFinset.mpr (km y hy)) inj
    bound (fun c _ ↦ by positivity)
  exact ar.trans (scaled_list_major (f:=val) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))

theorem charge_mark_class {M : Finset ℕ} {O high : List ℕ} {b cap tau : ℕ}
    (hb : M.card ≤ b) (base : tipCharge (cap+1) ≤ tau)
    (tag : ∀ y ∈ M, chargedMark O y = true) (within : ∀ y ∈ M, y ≤ cap → y ∈ high) :
    ∑ y ∈ M, (2:ℚ)/((y:ℚ)+1) ≤
      ((b*tau + (high.map (markExcess O tau)).sum : ℕ):ℚ)/suffixScale := by
  classical
  let e := markExcess O tau
  let z := (tau:ℚ)/(suffixScale:ℚ)
  have hbnd (y : ℕ) (hy : y ∈ M) : (2:ℚ)/((y:ℚ)+1) ≤
      z + (if y ∈ high then (e y:ℚ)/suffixScale else 0) := by
    by_cases hh : y ∈ high
    · rw [if_pos hh]
      change _ ≤ (tau:ℚ)/suffixScale + (e y:ℚ)/suffixScale
      rw [← add_div]
      apply (charge_le y).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hn : tipCharge y ≤ tau + e y := by
        simp only [e,markExcess, tag y hy,if_true]
        omega
      exact_mod_cast hn
    · rw [if_neg hh,add_zero]
      have far : cap < y := lt_of_not_ge fun h ↦ hh (within y hy h)
      exact (far_charge_le far).trans (div_le_div_of_nonneg_right (by exact_mod_cast base) (by positivity))
  have excess : (∑ y ∈ M, if y ∈ high then (e y:ℚ)/suffixScale else 0) ≤
      ((high.map e).sum:ℚ)/suffixScale := by
    rw [← Finset.sum_filter]
    apply scaled_list_major
    · intro y hy
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    · exact fun _ _ ↦ le_rfl
  have baseSum : (∑ _ ∈ M, z) ≤ ((b*tau:ℕ):ℚ)/suffixScale := by
    have hz : 0 ≤ z := by dsimp [z]; positivity
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]
    calc
      (M.card:ℚ) * z ≤ (b:ℚ)*z := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hz
      _ = _ := by dsimp [z]; ring
  have a := Finset.sum_le_sum hbnd
  rw [Finset.sum_add_distrib] at a
  rw [Nat.cast_add,add_div]
  exact a.trans (add_le_add baseSum excess)

theorem charge_mer_class {M : Finset ℕ} {cut : ℕ}
    (prime : ∀ y ∈ M, y.Prime) (ok : ∀ y ∈ M, y ∉ forbidden)
    (after : ∀ y ∈ M, cut ≤ y) (pure : ∀ y ∈ M, ∃ e : ℕ, y+1=2^e) :
    ∑ y ∈ M, (2:ℚ)/((y:ℚ)+1) ≤ (suffixMer cut:ℚ)/suffixScale := by
  classical
  let ex := fun y : ℕ ↦ Nat.log2 (y+1)
  have hpow (y : ℕ) (hy : y ∈ M) : y+1=2^(ex y) := by
    obtain ⟨e, he⟩ := pure y hy
    simp [ex,he]
  let V := M.filter (fun y ↦ ex y < 124)
  have vsub : V ⊆ M := Finset.filter_subset _ _
  have inj : Set.InjOn ex (V : Set ℕ) := by
    intro a ha b hb eq
    have hh := hpow a (vsub ha)
    rw [eq,← hpow b (vsub hb)] at hh
    omega
  have vmem (y : ℕ) (hy : y ∈ V) : ex y ∈ merExps :=
    mer_small_mem (Finset.mem_filter.mp hy).2 (prime y (vsub hy))
      (ok y (vsub hy)) (hpow y (vsub hy))
  have vsum : ∑ y ∈ V, (2:ℚ)/((y:ℚ)+1) ≤ ((merExps.map (merCost cut)).sum:ℚ)/suffixScale := by
    have bnd (y : ℕ) (hy : y ∈ V) :
        (2:ℚ)/((y:ℚ)+1) ≤ (merCost cut (ex y):ℚ)/suffixScale := by
      have eq : 2^(ex y)-1=y := by have hh := hpow y (vsub hy); omega
      simpa [merCost,eq,after y (vsub hy)] using charge_le y
    have ar := assigned_sum_le V merExps.toFinset ex (fun y ↦ (2:ℚ)/((y:ℚ)+1))
      (fun e ↦ (merCost cut e:ℚ)/suffixScale) (fun y hy ↦ List.mem_toFinset.mpr (vmem y hy))
      inj bnd (fun _ _ ↦ by positivity)
    exact ar.trans (scaled_list_major (f:=merCost cut) (Finset.Subset.refl _) (fun _ _ ↦ le_rfl))
  have rest := mersenne_tips_charge (M \ V) 124 (fun y hy ↦ by
    obtain ⟨hm,hv⟩ := Finset.mem_sdiff.mp hy
    have hge : 124 ≤ ex y := le_of_not_gt fun hlt ↦ hv (Finset.mem_filter.mpr ⟨hm,hlt⟩)
    exact ⟨ex y, hge, hpow y hm⟩)
  have tail : (4:ℚ)/2^124 ≤ 1/suffixScale := by norm_num [suffixScale]
  have sum := Finset.sum_sdiff (f:=fun y : ℕ ↦ (2:ℚ)/((y:ℚ)+1)) vsub
  simp only [suffixMer,Nat.cast_add,Nat.cast_one,add_div]
  rw [← sum]
  exact add_le_add (rest.trans tail) vsum

end Erdos1052Fast
