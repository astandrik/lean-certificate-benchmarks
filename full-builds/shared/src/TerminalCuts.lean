import Mathlib

namespace Erdos1052Frontier

theorem bonferroni_product {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by
        nlinarith only [mul_nonneg hfa.1 hsum]
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
        mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)

/-- A multiplicative upper certificate on the paths implies a necessary additive deficit. -/
theorem deficit_of_path_product {ι : Type*} (s : Finset ι) (f : ι → ℚ) (W L : ℚ)
    (hL : 0 < L) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1)
    (hprod : L ≤ W * ∏ i ∈ s, (1 - f i)⁻¹) :
    (L - W) / L ≤ ∑ i ∈ s, f i := by
  have pos : 0 < ∏ i ∈ s, (1 - f i) := Finset.prod_pos fun i hi ↦ sub_pos.mpr (hf i hi).2
  rw [Finset.prod_inv_distrib] at hprod
  have bound := mul_le_mul_of_nonneg_right hprod pos.le
  rw [mul_assoc, inv_mul_cancel₀ pos.ne', mul_one] at bound
  have h := (mul_le_mul_of_nonneg_left
    (bonferroni_product s f (fun i hi ↦ ⟨(hf i hi).1, (hf i hi).2.le⟩)) hL.le).trans bound
  apply (div_le_iff₀ hL).2
  linarith only [h]

/-- Each terminal at t contributes at most the Graham factor (t+1)/(t-1). -/
theorem terminal_deficit (s : Finset ℕ) (W L : ℚ) (hL : 0 < L)
    (hs : ∀ r ∈ s, 2 ≤ r)
    (growth : L ≤ W * ∏ t ∈ s, (((t : ℚ) + 1) / ((t : ℚ) - 1))) :
    (L - W) / L ≤ ∑ t ∈ s, (2 / ((t : ℚ) + 1)) := by
  apply deficit_of_path_product s _ W L hL
  · intro t ht
    have ht' : (2 : ℚ) ≤ t := by exact_mod_cast hs t ht
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).2
      linarith
  · convert growth using 2
    apply Finset.prod_congr rfl
    intro t ht
    have ht' : (2 : ℚ) ≤ t := by exact_mod_cast hs t ht
    have hp : (t : ℚ) + 1 ≠ 0 := by positivity
    have eq : 1 - 2 / ((t : ℚ)+1) = ((t : ℚ)-1) / ((t : ℚ)+1) := by
      field_simp
      ring
    rw [eq, inv_div]

/-- Assign each actual terminal to its own available slot. -/
theorem assigned_sum_le {ι κ : Type*} (s : Finset ι) (slots : Finset κ)
    (key : ι → κ) (f : ι → ℚ) (v : κ → ℚ)
    (hmem : ∀ t ∈ s, key t ∈ slots)
    (hinj : Set.InjOn key (s : Set ι))
    (hbound : ∀ t ∈ s, f t ≤ v (key t)) (hpos : ∀ q ∈ slots, 0 ≤ v q) :
    ∑ t ∈ s, f t ≤ ∑ q ∈ slots, v q := by
  classical
  calc
    ∑ t ∈ s, f t ≤ ∑ t ∈ s, v (key t) := Finset.sum_le_sum hbound
    _ = ∑ q ∈ s.image key, v q := (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ q ∈ slots, v q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
        exact hmem t ht
      · exact fun q hq _ ↦ hpos q hq

theorem suffix_prune {κ : Type*} (s : Finset ℕ) (slots : Finset κ) (key : ℕ → κ)
    (v : κ → ℚ) (W L : ℚ) (hL : 0 < L) (hs : ∀ t ∈ s, 2 ≤ t)
    (growth : L ≤ W * ∏ t ∈ s, (((t : ℚ) + 1) / ((t : ℚ) - 1)))
    (hmem : ∀ t ∈ s, key t ∈ slots) (hinj : Set.InjOn key (s : Set ℕ))
    (hbound : ∀ t ∈ s, 2 / ((t : ℚ) + 1) ≤ v (key t))
    (hpos : ∀ q ∈ slots, 0 ≤ v q) (kill : ∑ q ∈ slots, v q < (L - W) / L) : False :=
  (not_lt_of_ge ((terminal_deficit s W L hL hs growth).trans
    (assigned_sum_le s slots key _ v hmem hinj hbound hpos))) kill

theorem dyadic_sum (e n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℚ) / 2 ^ (e + i) =
      4 / 2 ^ e - 4 / 2 ^ (e + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show e + (n + 1) = (e + n) + 1 by omega, pow_succ]
    ring

/-- The total charge of arbitrary distinct Mersenne exponents starting at e. -/
theorem mersenne_charge_le (E : Finset ℕ) (e : ℕ) (h : ∀ a ∈ E, e ≤ a) :
    ∑ a ∈ E, (2 : ℚ) / 2 ^ a ≤ 4 / 2 ^ e := by
  classical
  let n := E.sup id + 1
  have inj : Set.InjOn (fun a ↦ a - e) (E : Set ℕ) := by
    intro a ha b hb eq
    have ha' := h a ha
    have hb' := h b hb
    change a-e=b-e at eq
    omega
  have bound : ∑ a ∈ E, (2 : ℚ) / 2 ^ a ≤
      ∑ i ∈ Finset.range n, (2 : ℚ) / 2 ^ (e + i) := by
    apply assigned_sum_le E (Finset.range n) (fun a ↦ a-e) _ _
    · intro a ha
      have ha' : a ≤ E.sup id := Finset.le_sup (f := id) ha
      apply Finset.mem_range.mpr
      dsimp [n]
      omega
    · exact inj
    · intro a ha
      rw [show e + (a - e) = a by have := h a ha; omega]
    · intro q _
      positivity
  rw [dyadic_sum] at bound
  exact bound.trans (sub_le_self _ (by positivity))

/-- Upper rounding in the concrete certificate uses (a+n)/(n+1). -/
theorem ceil_certificate (a n : ℕ) : a ≤ (a+n)/(n+1) * (n+1) := by
  have h := Nat.mod_add_div (a+n) (n+1)
  have hlt := Nat.mod_lt (a+n) (by omega : 0 < n+1)
  rw [Nat.mul_comm (n+1)] at h
  omega

theorem rounded_terminal_charge (t scale : ℕ) (hs : 0 < scale) :
    (2 : ℚ) / ((t : ℚ)+1) ≤ (((2*scale+t)/(t+1) : ℕ) : ℚ) / scale := by
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hs)).2
  exact_mod_cast ceil_certificate (2*scale) t

/-- Collect independently rounded slot weights and one separate tail allowance. -/
theorem rounded_suffix_prune {κ : Type*} (s : Finset ℕ) (slots : Finset κ)
    (v : κ → ℕ) (scale margin weight excess : ℕ) (hS : 0 < scale) (hw : 0 < weight)
    (hnecessary : (margin : ℚ) / weight ≤ ∑ t ∈ s, (2 / ((t : ℚ)+1)))
    (hb : ∑ t ∈ s, (2 / ((t : ℚ)+1)) ≤
      (∑ i ∈ slots, (v i : ℚ) / scale) + (excess : ℚ) / scale)
    (kill : ((∑ i ∈ slots, v i) + excess) * weight < margin * scale) : False := by
  have hscale : 0 < (scale : ℚ) := by exact_mod_cast hS
  have hweight : 0 < (weight : ℚ) := by exact_mod_cast hw
  rw [← Finset.sum_div, ← add_div] at hb
  have killed : ((∑ i ∈ slots, (v i : ℚ)) + (excess : ℚ)) / scale < (margin : ℚ) / weight := by
    apply (div_lt_div_iff₀ hscale hweight).2
    exact_mod_cast kill
  exact (not_lt_of_ge (hnecessary.trans hb)) killed

/-- The integer margin implemented in the search is the relative gap to R(1-1/T). -/
theorem margin_identity (A x T R W : ℚ) (hA : 0 < A) (hT : 1 < T) (hR : 0 < R)
    (h : W * A = x * R) :
    ((A-x)*T-A)/(A*(T-1)) = (R*((T-1)/T)-W)/(R*((T-1)/T)) := by
  have hT0 : T ≠ 0 := by linarith
  have hTm : T-1 ≠ 0 := by linarith
  field_simp [hA.ne', hR.ne', hT0, hTm]
  nlinarith only [congrArg (fun y : ℚ ↦ y*T) h]

end Erdos1052Frontier

#print axioms Erdos1052Frontier.terminal_deficit
#print axioms Erdos1052Frontier.suffix_prune
#print axioms Erdos1052Frontier.mersenne_charge_le
#print axioms Erdos1052Frontier.rounded_suffix_prune
#print axioms Erdos1052Frontier.margin_identity
