import FirstEdgeBound
import EarlyGapNumbers
import PruneAt

/-! Достаточность вычислительных коэффициентов и безопасное округление. -/

namespace Erdos1052FirstEdge

open Finset Erdos1052Fast Erdos1052Tail Erdos1052Frontier

theorem factor_min (t : ℕ) : 2 ≤ EarlyGapNumbers.factor t := by
  rcases EarlyGapNumbers.factor_eq_cases t with h|h <;> omega

theorem factor_step {c y : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hy : y.Prime) (hy2 : y ≠ 2) (divides : c ∣ y+1) :
    EarlyGapNumbers.factor c * c ≤ y+1 := by
  rcases EarlyGapNumbers.factor_eq_cases c with h2|h4
  · rw [h2]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hy hy2 divides
  · obtain ⟨a,ha⟩ := divides
    have odd_c := Nat.odd_iff.mp (hc.odd_of_ne_two hc2)
    have odd_y := Nat.odd_iff.mp (hy.odd_of_ne_two hy2)
    have even : (y+1)%2=0 := by omega
    rw [ha, Nat.mul_mod, odd_c, one_mul, Nat.mod_mod] at even
    have pa : 0 < a := by
      by_contra! zero
      rw [show a = 0 by omega, mul_zero] at ha
      omega
    have notTwo : a ≠ 2 := by
      intro eq
      rw [eq] at ha
      have ey : 2*c-1 = y := by omega
      obtain ⟨d,large,small,divD⟩ := EarlyGapNumbers.factor_four_divisor h4
      rw [ey] at small divD
      rcases (Nat.dvd_prime hy).mp divD with hd|hd <;> omega
    rw [h4,ha,mul_comm 4 c]
    exact Nat.mul_le_mul_left c (by omega)

def tipDeficit (y : ℕ) : ℚ := deficit (EarlyGapNumbers.factor y) y

theorem tipDeficit_le_default (y : ℕ) : tipDeficit y ≤ (2:ℚ)/((y:ℚ)+1) := by
  have min : (2:ℚ) ≤ EarlyGapNumbers.factor y := by exact_mod_cast factor_min y
  have positive : (0:ℚ) < (EarlyGapNumbers.factor y:ℚ) := by linarith
  unfold tipDeficit deficit
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr min) (show (0:ℚ) ≤ (y:ℚ)+1 by positivity)]

theorem tipDeficit_le_price (y : ℕ) :
    tipDeficit y ≤ (EarlyGapNumbers.price y:ℚ)/suffixScale := by
  let a := EarlyGapNumbers.factor y
  let d := a*(y+1)
  let n := (a+2)*suffixScale
  have aPos : 0 < a := by dsimp [a]; have h := factor_min y; omega
  have dPos : 0 < d := Nat.mul_pos aPos (Nat.succ_pos _)
  have h := ceil_certificate n (d-1)
  have rewriteD : d-1+1=d := by omega
  rw [rewriteD] at h
  have price : EarlyGapNumbers.price y = (n+(d-1))/d := by
    unfold EarlyGapNumbers.price
    dsimp only [n,d,a]
    rfl
  rw [price]
  unfold tipDeficit deficit
  apply (div_le_div_iff₀
    (show 0 < (a:ℚ)*((y:ℚ)+1) from mul_pos (by exact_mod_cast aPos) (by positivity))
    (by exact_mod_cast suffixScale_pos)).2
  exact_mod_cast h

theorem stronger_target_deficit {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) :
    let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
    (L-weight X)/L ≤ ∑ t ∈ tips U X, tipDeficit t := by
  dsimp only
  apply improved_deficit C.forest (fun r hr ↦ by have hr' := (C.allow r hr).1; omega)
    EarlyGapNumbers.factor factor_min
  · intro c hc y hy d
    obtain ⟨primeC,not2C⟩ := C.forest.hP c (Finset.mem_sdiff.mp hc).1
    obtain ⟨primeY,not2Y⟩ := C.forest.hP y (Finset.mem_sdiff.mp hy).1
    exact factor_step primeC not2C primeY not2Y d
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

end Erdos1052FirstEdge

#print axioms Erdos1052FirstEdge.stronger_target_deficit
