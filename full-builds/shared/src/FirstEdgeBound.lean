import ForestTips

/-! Оценка пути с доступной нижней границей первого множителя. -/

namespace Erdos1052FirstEdge

open Finset Erdos1052Tail Erdos1052Frontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound)

def pathWeight (a q : ℕ) : ℚ :=
  (a:ℚ)*((q:ℚ)+1)/((a:ℚ)*(q:ℚ)-2)

def deficit (a q : ℕ) : ℚ :=
  ((a:ℚ)+2)/((a:ℚ)*((q:ℚ)+1))

private theorem positive_denominator {a q : ℕ} (ha : 2 ≤ a) (hq : 2 ≤ q) :
    (0:ℚ) < (a:ℚ)*(q:ℚ)-2 := by
  have ac : (2:ℚ) ≤ a := by exact_mod_cast ha
  have qc : (2:ℚ) ≤ q := by exact_mod_cast hq
  nlinarith only [ac, qc, mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr qc)]

private theorem weight_le {a q : ℕ} (ha : 2 ≤ a) (hq : 2 ≤ q) :
    1 + 1/(q:ℚ) ≤ pathWeight a q := by
  have qpos : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have eq : (1:ℚ)+1/q = ((q:ℚ)+1)/q := by
    field_simp [qpos.ne']
  rw [eq]
  unfold pathWeight
  apply (div_le_div_iff₀ qpos (positive_denominator ha hq)).2
  nlinarith only [qpos]

private theorem pathWeight_le_default {a q : ℕ} (ha : 2 ≤ a) (hq : 2 ≤ q) :
    pathWeight a q ≤ ((q:ℚ)+1)/((q:ℚ)-1) := by
  have ac : (2:ℚ) ≤ a := by exact_mod_cast ha
  have qc : (2:ℚ) ≤ q := by exact_mod_cast hq
  unfold pathWeight
  apply (div_le_div_iff₀ (positive_denominator ha hq) (by linarith)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr ac) (show (0:ℚ) ≤ (q:ℚ)+1 by positivity)]

private theorem pathWeight_step {a b c y : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hy : 2 ≤ y) (step : a*c ≤ y+1) :
    (1 + 1/(c:ℚ)) * pathWeight b y ≤ pathWeight a c := by
  have cp : (0:ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have yq : (2:ℚ) ≤ y := by exact_mod_cast hy
  have growth : (a:ℚ)*(c:ℚ) ≤ (y:ℚ)+1 := by exact_mod_cast step
  have down : ((y:ℚ)+1)/((y:ℚ)-1) ≤ (a:ℚ)*(c:ℚ)/((a:ℚ)*(c:ℚ)-2) := by
    apply (div_le_div_iff₀ (by linarith) (positive_denominator ha hc)).2
    nlinarith only [growth]
  calc
    _ ≤ (1 + 1/(c:ℚ)) * (((y:ℚ)+1)/((y:ℚ)-1)) :=
      mul_le_mul_of_nonneg_left (pathWeight_le_default hb hy) (by positivity)
    _ ≤ (1 + 1/(c:ℚ)) * ((a:ℚ)*(c:ℚ)/((a:ℚ)*(c:ℚ)-2)) :=
      mul_le_mul_of_nonneg_left down (by positivity)
    _ = _ := by
      unfold pathWeight
      field_simp [(positive_denominator ha hc).ne',cp.ne']

theorem improved_tip_product {P X : Finset ℕ} (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3)
    (factor : ℕ → ℕ) (hfactor : ∀ c, 2 ≤ factor c)
    (first : ∀ c ∈ P \ X, ∀ y ∈ P \ X, c ∣ y+1 → factor c*c ≤ y+1) :
    ∏ y ∈ P \ X, (1 + 1/(y:ℚ)) ≤ ∏ t ∈ tips P X, pathWeight (factor t) t := by
  classical
  let Q := P \ X
  have inP : ∀ {p}, p ∈ Q → p ∈ P := fun h ↦ (Finset.mem_sdiff.mp h).1
  have noOne : 1 ∉ Q := fun h ↦ Nat.not_prime_one (C.hP 1 (inP h)).1
  let g (y : ℕ) := if h : ∃ q ∈ Q, q ∣ y+1 then h.choose else 1
  have gmem (y : ℕ) : g y ∈ Q ↔ ∃ q ∈ Q, q ∣ y+1 := by
    by_cases h : ∃ q ∈ Q, q ∣ y+1
    · exact ⟨fun _ ↦ h, fun _ ↦ by simpa [g,h] using h.choose_spec.1⟩
    · simp [g,h,noOne]
  have gdvd (y : ℕ) (hy : g y ∈ Q) : g y ∣ y+1 := by
    have h := (gmem y).mp hy
    simpa [g,h] using h.choose_spec.2
  have eq : Q.filter (fun y ↦ g y ∉ Q) = tips P X := by
    ext y
    simp [tips,Q,gmem]
  rw [← eq]
  apply path_bound g (fun q ↦ pathWeight (factor q) q) Q.card Q rfl
  · exact fun y hy ↦ (C.hP y (inP hy)).1.pos
  · intro y hy hc
    have growth := first (g y) hc y hy (gdvd y hc)
    have two := (C.hP _ (inP hc)).1.two_le
    have mul := Nat.mul_le_mul_right (g y) (hfactor (g y))
    omega
  · intro y hy z hz hc he
    have hc' : g z ∈ Q := he ▸ hc
    exact C.s3 _ (C.hP _ (inP hc)).1 (C.hP _ (inP hc)).2 (h3 _ (inP hc))
      y (inP hy) z (inP hz) (gdvd _ hc) (he ▸ gdvd _ hc')
  · exact fun y hy ↦ weight_le (hfactor y) (C.hP y (inP hy)).1.two_le
  · intro y hy hc
    exact pathWeight_step (hfactor (g y)) (hfactor y) (C.hP _ (inP hc)).1.two_le
      (C.hP _ (inP hy)).1.two_le (first (g y) hc y hy (gdvd y hc))

theorem improved_deficit {P X : Finset ℕ} (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3)
    (factor : ℕ → ℕ) (hfactor : ∀ c, 2 ≤ factor c)
    (first : ∀ c ∈ P \ X, ∀ y ∈ P \ X, c ∣ y+1 → factor c*c ≤ y+1)
    (W L : ℚ) (hW : 0 ≤ W) (hL : 0 < L)
    (growth : L ≤ W * ∏ y ∈ P \ X, (1 + 1/(y:ℚ))) :
    (L-W)/L ≤ ∑ t ∈ tips P X, deficit (factor t) t := by
  have hq (t : ℕ) (mem : t ∈ tips P X) : 2 ≤ t :=
    (C.hP t (Finset.mem_sdiff.mp (Finset.mem_filter.mp mem).1).1).1.two_le
  have bounds (t : ℕ) (mem : t ∈ tips P X) :
      let x := deficit (factor t) t
      (0 ≤ x ∧ x < 1) ∧ (1-x)⁻¹ = pathWeight (factor t) t := by
    have td := positive_denominator (hfactor t) (hq t mem)
    have aa : (0:ℚ) < (factor t:ℚ) := by exact_mod_cast (by have ht := hfactor t; omega : 0 < factor t)
    have dd : (0:ℚ) < (factor t:ℚ)*((t:ℚ)+1) := by positivity
    refine ⟨⟨by unfold deficit; positivity, ?_⟩, ?_⟩
    · unfold deficit
      apply (div_lt_iff₀ dd).mpr
      nlinarith only [td]
    · unfold deficit pathWeight
      have reduced : (1:ℚ) - ((factor t:ℚ)+2)/((factor t:ℚ)*((t:ℚ)+1)) =
          ((factor t:ℚ)*(t:ℚ)-2)/((factor t:ℚ)*((t:ℚ)+1)) := by
        field_simp [dd.ne']
        ring
      rw [reduced,inv_div]
  apply deficit_of_path_product (tips P X) _ W L hL (fun t h ↦ (bounds t h).1)
  have eq : (∏ t ∈ tips P X, (1-deficit (factor t) t)⁻¹) =
      ∏ t ∈ tips P X, pathWeight (factor t) t := by
    exact Finset.prod_congr rfl (fun t ht ↦ (bounds t ht).2)
  rw [eq]
  exact growth.trans (mul_le_mul_of_nonneg_left (improved_tip_product C h3 factor hfactor first) hW)

end Erdos1052FirstEdge

#print axioms Erdos1052FirstEdge.improved_deficit
