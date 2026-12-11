import RestrictedTipProgression
import TipProgressionBound

/-! Допустимый кандидат остаётся в прогрессии после каждого шага фильтра. -/
namespace RestrictedTipProgression

open Erdos1052Fast

private theorem advance_le {reject : Nat → Bool} {stride fuel i j : Nat}
    (le : i ≤ j) (accept : reject (stride * j - 1) = false) : advance reject stride fuel i ≤ j := by
  induction fuel generalizing i with
  | zero => exact le
  | succ fuel ih =>
    unfold advance
    split
    next test =>
      have strict : i < j := by
        apply Nat.lt_of_le_of_ne le
        intro same
        subst i
        rw [accept] at test
        exact Bool.false_ne_true test
      exact ih (Nat.succ_le_of_lt strict)
    next => exact le

theorem lower_le {q cap stride : Nat} (reject : Nat → Bool) (fuel : Nat)
    (pos : 0 < stride) (far : cap < q) (multiple : stride ∣ q + 1) (accept : reject q = false) :
    lower reject fuel cap stride ≤ q := by
  obtain ⟨j, value⟩ := multiple
  have index : (cap + 1) / stride + 1 ≤ j := by
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm j stride, ← value]
    omega
  have point : stride * j - 1 = q := by omega
  have atIndex : reject (stride * j - 1) = false := by rwa [point]
  have step := advance_le (reject := reject) (stride := stride) (fuel := fuel) index atIndex
  rw [← point]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left stride step) 1

theorem lower_budgetZero {q cap stride : Nat} (factors : List Nat) (fuel : Nat)
    (pos : 0 < stride) (far : cap < q) (prime : q.Prime)
    (multiple : stride ∣ q + 1) (unmarked : ¬ 3 ∣ q + 1) :
    lower (budgetZero factors) fuel cap stride ≤ q := by
  apply lower_le _ _ pos far multiple
  have mark : ((q + 1) % 3 == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    exact unmarked (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm))
  have composite : TipProgression.properDivisor factors q = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d, _, test⟩ := List.any_eq_true.mp h
    obtain ⟨large, small, divides⟩ := of_decide_eq_true test
    rcases prime.eq_one_or_self_of_dvd d divides with one | same <;> omega
  simp [budgetZero, mark, composite]

private theorem start_le (reject : Nat → Bool) (stride fuel i : Nat) :
    i ≤ advance reject stride fuel i := by
  induction fuel generalizing i with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold advance
    split
    · exact (Nat.le_succ i).trans (ih (i + 1))
    · exact le_rfl

theorem deficit_le_price {q cap stride : Nat} (factors : List Nat) (fuel : Nat)
    (keep : Nat → Bool) (parentFuel : Nat)
    (pos : 0 < stride) (far : cap < q) (prime : q.Prime)
    (multiple : stride ∣ q + 1) (unmarked : ¬ 3 ∣ q + 1) :
    Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor keep parentFuel q) q ≤
      (PaletteClosed.tipCharge (lower (budgetZero factors) fuel cap stride) : ℚ) /
        PaletteClosed.suffixScale := by
  apply (FilteredFirstEdge.deficit_le_default keep parentFuel q).trans
  let i := (cap + 1) / stride + 1
  have hi : cap + 1 < stride * i := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_succ_self _
  have earlier := Nat.mul_le_mul_left stride (start_le (budgetZero factors) stride fuel i)
  have hcap : cap < lower (budgetZero factors) fuel cap stride := by
    change cap < stride * advance (budgetZero factors) stride fuel i - 1
    omega
  have positive := (Nat.zero_le cap).trans_lt hcap
  have lower_q := lower_budgetZero factors fuel pos far prime multiple unmarked
  have hlt : lower (budgetZero factors) fuel cap stride - 1 < q := by omega
  have rounded := far_charge_le hlt
  rw [Nat.sub_add_cancel positive] at rounded
  exact rounded

end RestrictedTipProgression

#print axioms RestrictedTipProgression.lower_le
#print axioms RestrictedTipProgression.lower_budgetZero
#print axioms RestrictedTipProgression.deficit_le_price
