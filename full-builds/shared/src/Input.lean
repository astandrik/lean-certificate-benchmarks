import Checkpoint
import GoalBridge

/-! Соответствие точного натурального окна и рациональных весов алгоритма. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail Erdos1052Window

theorem weight_ratio (U : Finset ℕ) :
    weight U = ((∏ y ∈ U, (y+1) : ℕ):ℚ) / ((∏ y ∈ U, y : ℕ):ℚ) := by
  unfold weight
  rw [Finset.prod_div_distrib]
  push_cast
  rfl

theorem problem_of_window {U : Finset ℕ} {k : ℕ} (W : Window k U) :
    Problem U (9^k) (8^k) Bound ∧ ∑ r ∈ U, (r+1).factorization 3 ≤ 2*k-2 := by
  obtain ⟨e, hdiv⟩ := W.divides
  have hp : ∀ r ∈ U, r.Prime ∧ r ≠ 2 := fun r hr ↦ ⟨(W.allowed r hr).1, by
    have := (W.allowed r hr).2.1; omega⟩
  obtain ⟨F,sq⟩ := forest_and_squarefree_of_dvd hp hdiv
  have den : (0:ℕ) < ∏ r ∈ U, r :=
    Finset.prod_pos fun r hr ↦ (W.allowed r hr).1.pos
  have hpq : (0:ℚ) < ((∏ r ∈ U, r : ℕ):ℚ) := by exact_mod_cast den
  have h8 : (0:ℚ) < ((8^k : ℕ):ℚ) := by positivity
  refine ⟨⟨F, sq, fun r hr ↦ (W.allowed r hr).2, by positivity, by positivity,
    by decide, ?_, ?_⟩, ?_⟩
  · rw [weight_ratio]
    apply (div_lt_div_iff₀ hpq h8).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using W.upper :
      (∏ r ∈ U, (r+1)) * 8^k < 9^k * (∏ r ∈ U, r))
  · rw [weight_ratio, div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos h8 (by norm_num [Bound])) hpq).mpr
    have hl := W.lower
    have hu := W.upper
    have basic {a b d : ℕ} (lt : a < b) (h : d*b ≤ (d+1)*a) : (d-1)*b ≤ d*a := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.succ_sub_one]; nlinarith
    have rel := basic hu hl
    exact_mod_cast (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using rel : 9^k * (Bound-1) * (∏ r ∈ U, r) ≤ (∏ r ∈ U, (r+1)) * (8^k * Bound))
  · exact ternary_ledger_of_dvd (fun r hr ↦ ⟨(W.allowed r hr).1, by
      have := (W.allowed r hr).2.1; omega⟩) hdiv

end Erdos1052Fast

#print axioms Erdos1052Fast.problem_of_window
