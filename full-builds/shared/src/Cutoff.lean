import Mathlib

namespace Erdos1052Tail

/-- Верхняя граница относительного дефицита через неравенство Бернулли. -/
theorem tail_deficit_le {N : ℕ} (hN : 5 ≤ N) (e : ℕ) :
    1 - ((((N : ℚ) - 1) / (N + 1)) ^ e * (((N : ℚ) - 3) / (N + 1))) ≤
      (2 * (e : ℚ) + 4) / (N + 1) := by
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hden : (0 : ℚ) < N + 1 := by linarith
  let x : ℚ := 1 / ((N : ℚ) + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h4 : 4 * x ≤ 1 := by
    dsimp [x]
    rw [mul_one_div, div_le_iff₀ hden]
    linarith
  have h2eq : ((N : ℚ) - 1) / (N + 1) = 1 - 2 * x := by
    dsimp [x]
    field_simp
    ring
  have h4eq : ((N : ℚ) - 3) / (N + 1) = 1 - 4 * x := by
    dsimp [x]
    field_simp
    ring
  have hbernoulli : 1 + (e : ℚ) * (-(2 * x)) ≤ (1 + -(2 * x)) ^ e :=
    one_add_mul_le_pow (by linarith) e
  rw [← sub_eq_add_neg] at hbernoulli
  have hm := mul_le_mul_of_nonneg_right hbernoulli (show 0 ≤ 1 - 4 * x by linarith)
  rw [h2eq, h4eq, div_eq_mul_one_div]
  change 1 - ((1 - 2 * x) ^ e * (1 - 4 * x)) ≤ (2 * (e : ℚ) + 4) * x
  nlinarith only [hm, mul_nonneg (Nat.cast_nonneg e : (0 : ℚ) ≤ e) (sq_nonneg x)]

/-- Рациональный положительный дефицит `a / d` ограничивает следующий номер целочисленно. -/
theorem next_ceiling_of_deficit {N e a d : ℕ} (hN : 5 ≤ N) (ha : 0 < a) (hd : 0 < d)
    (hgap : (a : ℚ) / d ≤
      1 - ((((N : ℚ) - 1) / (N + 1)) ^ e * (((N : ℚ) - 3) / (N + 1)))) :
    N + 1 ≤ ((2 * e + 4) * d) / a := by
  have bound := hgap.trans (tail_deficit_le hN e)
  have hc := (div_le_div_iff₀ (show (0 : ℚ) < d by exact_mod_cast hd)
    (show (0 : ℚ) < N + 1 by positivity)).mp bound
  have hn : a * (N + 1) ≤ (2 * e + 4) * d := by exact_mod_cast hc
  exact (Nat.le_div_iff_mul_le ha).mpr (by simpa only [Nat.mul_comm (N + 1) a] using hn)

/-- Если произведение ещё может достичь цели, порог вычисляется целым делением без степеней. -/
theorem next_ceiling_of_possible {N e a d : ℕ} (hN : 5 ≤ N) (ha : 0 < a) (hd : 0 < d)
    (hpossible : 1 ≤ (1 - (a : ℚ) / d) *
      ((((N : ℚ) + 1) / (N - 1)) ^ e * (((N : ℚ) + 1) / (N - 3)))) :
    N + 1 ≤ ((2 * e + 4) * d) / a := by
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℚ) < N - 1 := by linarith
  have h3 : (0 : ℚ) < N - 3 := by linarith
  have hM : 0 < ((((N : ℚ) + 1) / (N - 1)) ^ e * (((N : ℚ) + 1) / (N - 3))) := by positivity
  have hi := (div_le_iff₀ hM).mpr hpossible
  have reciprocal : 1 / ((((N : ℚ) + 1) / (N - 1)) ^ e * (((N : ℚ) + 1) / (N - 3))) =
      ((((N : ℚ) - 1) / (N + 1)) ^ e * (((N : ℚ) - 3) / (N + 1))) := by
    simp only [one_div, mul_inv_rev, ← inv_pow, inv_div, mul_comm]
  rw [reciprocal] at hi
  apply next_ceiling_of_deficit hN ha hd
  linarith

end Erdos1052Tail

#print axioms Erdos1052Tail.tail_deficit_le
#print axioms Erdos1052Tail.next_ceiling_of_possible
