import GapPruneProof
import FilteredFirstEdgeCore

/-! Нижняя граница первого множителя цепи по произвольному безопасному фильтру. -/
namespace FilteredFirstEdge

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier Erdos1052FirstEdge

private theorem first_pos (allow : ℕ → Bool) (fuel : ℕ) : 0 < firstIndex allow fuel := by
  induction fuel with
  | zero =>
    change 0 < (1 : ℕ)
    exact Nat.zero_lt_succ 0
  | succ n ih =>
    simp only [firstIndex]
    split
    · omega
    · exact ih

private theorem first_le {allow : ℕ → Bool} {k : ℕ} (positive : 0 < k)
    (allowed : allow k = true) (fuel : ℕ) : firstIndex allow fuel ≤ k := by
  induction fuel with
  | zero => simpa only [firstIndex] using (show 1 ≤ k by omega)
  | succ n ih =>
    simp only [firstIndex]
    split
    next failed =>
      have distinct : firstIndex allow n ≠ k := by
        intro eq
        exact Bool.false_ne_true ((eq ▸ failed.2).symm.trans allowed)
      omega
    next => exact ih

theorem factor_min (keep : ℕ → Bool) (fuel q : ℕ) : 2 ≤ factor keep fuel q := by
  unfold factor
  have h := first_pos (fun i ↦ keep (2 * i * q - 1)) fuel
  omega

theorem factor_step {keep : ℕ → Bool} (hkeep : PaletteGeneric.PrimeFilter keep)
    (fuel : ℕ) {c y : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hy : y.Prime) (hy2 : y ≠ 2)
    (allowed : y ∉ forbidden) (divides : c ∣ y + 1) : factor keep fuel c * c ≤ y + 1 := by
  obtain ⟨a, eq⟩ := divides
  have oddC := Nat.odd_iff.mp (hc.odd_of_ne_two hc2)
  have oddY := Nat.odd_iff.mp (hy.odd_of_ne_two hy2)
  have even : (y + 1) % 2 = 0 := by omega
  rw [eq, Nat.mul_mod, oddC, one_mul, Nat.mod_mod] at even
  have pos : 0 < a := by
    by_contra! zero
    rw [show a = 0 by omega, mul_zero] at eq
    omega
  let k := a / 2
  have twice : 2 * k = a := by dsimp [k]; omega
  have value : 2 * k * c = y + 1 := by rw [twice, Nat.mul_comm, ← eq]
  have accepted : keep (2 * k * c - 1) = true := by
    rw [value, Nat.add_sub_cancel]
    exact hkeep hy allowed
  have bound := first_le (allow := fun i ↦ keep (2 * i * c - 1)) (by dsimp [k]; omega) accepted fuel
  rw [← value]
  exact Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 bound)

theorem deficit_le_default (keep : ℕ → Bool) (fuel q : ℕ) :
    deficit (factor keep fuel q) q ≤ (2 : ℚ) / ((q : ℚ) + 1) := by
  have least : (2 : ℚ) ≤ factor keep fuel q := by exact_mod_cast factor_min keep fuel q
  have positive : (0 : ℚ) < (factor keep fuel q : ℚ) := by linarith
  unfold deficit
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr least) (show (0 : ℚ) ≤ (q : ℚ) + 1 by positivity)]

theorem deficit_le_price (keep : ℕ → Bool) (fuel q : ℕ) :
    deficit (factor keep fuel q) q ≤ (price keep fuel q : ℚ) / suffixScale := by
  let a := factor keep fuel q
  let d := a * (q + 1)
  let n := (a + 2) * suffixScale
  have aPos : 0 < a := by dsimp [a]; have h := factor_min keep fuel q; omega
  have dPos : 0 < d := Nat.mul_pos aPos (Nat.succ_pos _)
  have rounded := ceil_certificate n (d - 1)
  rw [show d - 1 + 1 = d by omega] at rounded
  change deficit a q ≤ (((n + (d - 1)) / d : ℕ) : ℚ) / suffixScale
  unfold deficit
  apply (div_le_div_iff₀
    (show 0 < (a : ℚ) * ((q : ℚ) + 1) from mul_pos (by exact_mod_cast aPos) (by positivity))
    (by exact_mod_cast suffixScale_pos)).2
  exact_mod_cast rounded

theorem target_deficit {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (rep : Represents U X s)
    {keep : ℕ → Bool} (hkeep : PaletteGeneric.PrimeFilter keep) (fuel : ℕ) :
    let L := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)
    (L - weight X) / L ≤ ∑ t ∈ tips U X, deficit (factor keep fuel t) t := by
  dsimp only
  apply improved_deficit C.forest (fun r hr ↦ by have := (C.allow r hr).1; omega)
    (factor keep fuel) (factor_min keep fuel)
  · intro c hc y hy divides
    have inC := (Finset.mem_sdiff.mp hc).1
    have inY := (Finset.mem_sdiff.mp hy).1
    obtain ⟨primeC, notTwoC⟩ := C.forest.hP c inC
    obtain ⟨primeY, notTwoY⟩ := C.forest.hP y inY
    exact factor_step hkeep fuel primeC notTwoC primeY notTwoY (tip_allowed C inY) divides
  · exact (weight_pos C.forest rep.included).le
  · have hK : (0 : ℚ) < K := by exact_mod_cast C.posK
    have hH : (0 : ℚ) < H := by exact_mod_cast C.posH
    have hD : 1 < D := C.scale
    have hDp : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
    have hDm : (0 : ℚ) < ((D - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < D - 1 by omega)
    positivity
  · apply C.lower.trans
    have eq := Finset.prod_sdiff (f := fun r : ℕ ↦ ((r : ℚ) + 1) / r) rep.included
    have tail : (∏ r ∈ U \ X, (((r : ℚ) + 1) / r)) = ∏ r ∈ U \ X, (1 + 1 / (r : ℚ)) := by
      apply Finset.prod_congr rfl
      intro r hr
      have hp : (r : ℚ) ≠ 0 := by exact_mod_cast (C.forest.hP r (Finset.mem_sdiff.mp hr).1).1.ne_zero
      field_simp
    unfold weight
    rw [← eq, tail, mul_comm]

end FilteredFirstEdge

#print axioms FilteredFirstEdge.factor_step
#print axioms FilteredFirstEdge.target_deficit
