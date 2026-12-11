import TipProgression
import FilteredGapSound

/-! Обоснование цены далёкого простого по делимости его преемника. -/
namespace TipProgression

open Erdos1052Fast Erdos1052Tail Erdos1052Frontier

private theorem prime_no_proper_divisor (factors : List Nat) {q : Nat} (prime : q.Prime) :
    properDivisor factors q = false := by
  by_cases has : properDivisor factors q = true
  · obtain ⟨d, _, test⟩ := List.any_eq_true.mp has
    obtain ⟨large, small, divides⟩ := of_decide_eq_true test
    rcases prime.eq_one_or_self_of_dvd d divides with one | same <;> omega
  · exact Bool.eq_false_iff.mpr has

private theorem advance_ge (factors : List Nat) (stride fuel i : Nat) :
    i ≤ advance factors stride fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    unfold advance
    split
    · exact (Nat.le_succ i).trans (ih (i + 1))
    · exact le_rfl

private theorem advance_le {factors : List Nat} {stride fuel i j : Nat}
    (le : i ≤ j) (prime : (stride * j - 1).Prime) : advance factors stride fuel i ≤ j := by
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
        rw [prime_no_proper_divisor factors prime] at test
        exact Bool.false_ne_true test
      exact ih (Nat.succ_le_of_lt strict)
    next => exact le

theorem lower_le {q cap stride : Nat} (factors : List Nat) (fuel : Nat)
    (pos : 0 < stride) (far : cap < q) (prime : q.Prime) (multiple : stride ∣ q + 1) :
    lower factors fuel cap stride ≤ q := by
  obtain ⟨j, value⟩ := multiple
  have index : (cap + 1) / stride + 1 ≤ j := by
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm j stride, ← value]
    omega
  have point : stride * j - 1 = q := by omega
  have atIndex : (stride * j - 1).Prime := by rwa [point]
  have step := advance_le (factors := factors) (stride := stride) (fuel := fuel) index atIndex
  rw [← point]
  unfold lower
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left stride step) 1

private theorem cap_lt_lower {cap stride : Nat} (factors : List Nat) (fuel : Nat)
    (pos : 0 < stride) : cap < lower factors fuel cap stride := by
  let start := (cap + 1) / stride + 1
  have i : (cap + 1) / stride < start := Nat.lt_succ_self _
  have inside := (Nat.div_lt_iff_lt_mul pos).mp i
  have rest := Nat.mul_le_mul_left stride (advance_ge factors stride fuel start)
  rw [Nat.mul_comm start stride] at inside
  change cap < stride * advance factors stride fuel start - 1
  omega

theorem twice_dvd {c q : Nat} (odd_c : Odd c) (odd_q : Odd q) (divides : c ∣ q + 1) :
    2 * c ∣ q + 1 := by
  apply (Nat.coprime_two_left.mpr odd_c).mul_dvd_of_dvd_of_dvd _ divides
  obtain ⟨k, value⟩ := odd_q
  exact ⟨k + 1, by omega⟩

theorem deficit_le_price {q cap stride : Nat} (factors : List Nat) (fuel : Nat)
    (keep : Nat → Bool) (parentFuel : Nat)
    (pos : 0 < stride) (far : cap < q) (prime : q.Prime) (multiple : stride ∣ q + 1) :
    Erdos1052FirstEdge.deficit (FilteredFirstEdge.factor keep parentFuel q) q ≤
      (price factors fuel cap stride : ℚ) / PaletteClosed.suffixScale := by
  apply (FilteredFirstEdge.deficit_le_default keep parentFuel q).trans
  have lower_bound := lower_le factors fuel pos far prime multiple
  have positive : 0 < lower factors fuel cap stride :=
    Nat.lt_of_le_of_lt (Nat.zero_le cap) (cap_lt_lower factors fuel pos)
  have earlier : lower factors fuel cap stride - 1 < q := by omega
  have rounded := far_charge_le earlier
  rw [Nat.sub_add_cancel positive] at rounded
  exact rounded

end TipProgression

#print axioms TipProgression.lower_le
#print axioms TipProgression.twice_dvd
#print axioms TipProgression.deficit_le_price
