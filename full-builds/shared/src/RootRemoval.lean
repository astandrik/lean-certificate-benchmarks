import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.RingNF

/-!
Удаление большого простого делителя из баланса задачи Эрдёша № 1052.
Вспомогательные леммы о делителе и порядке двойки взяты из работы
@ptc-prover-bot, Left to Solve, PR 56545 (Apache-2.0).
-/

namespace Erdos1052Root

open Finset

theorem exists_prime_mod3_two : ∀ n : ℕ, n % 3 = 2 → ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    have hq := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hq3 : n.minFac % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h
      have : 3 ∣ n := h3.trans ⟨m, hm⟩
      omega
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨n.minFac, hq, ⟨m, hm⟩, h2⟩
    · have h1 : n.minFac % 3 = 1 := by omega
      have hm3 : m % 3 = 2 := by
        have : (n.minFac * m) % 3 = 2 := by rw [← hm]; exact hn
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < n := by
        have h2le := hq.two_le
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h] at hm3; simp at hm3
          · exact h
        rw [hm]; nlinarith
      obtain ⟨q, hqp, hqd, hq2⟩ := ih m hmlt hm3
      exact ⟨q, hqp, hqd.trans (Dvd.intro_left _ hm.symm), hq2⟩

theorem two_pow_add_one_mod_nine (p : ℕ) (hp : p % 6 = 5) : (2 ^ p + 1) % 9 = 6 := by
  have h : p = 6 * (p / 6) + 5 := by omega
  rw [h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem prime_factor_order (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2 ^ p + 1) : 2 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ p = -1 := by linear_combination hz
  have hone : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hm1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    exact h2ne h2
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hone
  have hndp : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro h
    have := (orderOf_dvd_iff_pow_eq_one).mp h
    rw [hneg] at this
    exact hm1 this
  have hpow := pow_orderOf_eq_one (2 : ZMod q)
  have hd2p : orderOf (2 : ZMod q) = 2 * p := by
    obtain ⟨y, z, hy, hz', hyz⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hy with h1 | h1
    · subst h1
      rw [one_mul] at hyz
      exact absurd (hyz ▸ hz') hndp
    · subst h1
      rcases (Nat.dvd_prime hp).mp hz' with h2 | h2
      · subst h2
        exfalso
        rw [← hyz] at hpow
        have h3z : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast
          linear_combination hpow
        rw [ZMod.natCast_eq_zero_iff] at h3z
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3z)
      · rw [← hyz, h2]
  have := ZMod.orderOf_dvd_card_sub_one h2ne
  rw [hd2p] at this
  exact this

theorem marked_root {p k : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hsize : 2 < p) (hp3 : p % 3 = 2)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (balance : (2^p + 1) * (∏ r ∈ T, (r+1)) = 2^(p-3*k) * 9^k * (∏ r ∈ T, r)) :
    ∃ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ 2*p < q ∧ 3*q ∣ 2^p+1 ∧ 6 ∣ q+1 := by
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h9 := two_pow_add_one_mod_nine p (by omega)
  have hs : 3 ∣ 2^p+1 := by omega
  obtain ⟨q, hprime, ⟨a, ha⟩, hmod⟩ :=
    exists_prime_mod3_two ((2^p+1)/3) (by omega)
  have hfund : 3*q ∣ 2^p+1 := by
    refine ⟨a, ?_⟩
    rw [Nat.mul_assoc, ← ha, Nat.mul_div_cancel' hs]
  have hseed : q ∣ 2^p+1 := (dvd_mul_left q 3).trans hfund
  have htwo : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hthree : q ≠ 3 := by omega
  have stride := prime_factor_order p q hp hprime hthree hseed
  have lower := Nat.le_of_dvd (show 0 < q-1 by have := hprime.two_le; omega) stride
  have hmember : q ∈ T := by
    have hd : q ∣ 2^(p-3*k) * 9^k * (∏ r ∈ T, r) := by
      rw [← balance]
      exact dvd_mul_of_dvd_left hseed _
    rcases hprime.dvd_mul.mp hd with hab | hprod
    · rcases hprime.dvd_mul.mp hab with h2 | h9'
      · exact (htwo ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
          (hprime.dvd_of_dvd_pow h2))).elim
      · have hq9 := hprime.dvd_of_dvd_pow h9'
        have hq3 := hprime.dvd_of_dvd_pow (show q ∣ 3^2 from hq9)
        exact (hthree ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hq3)).elim
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hprod
      rwa [(Nat.prime_dvd_prime_iff_eq hprime (hT r hr).1).mp hqr]
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two htwo)
  exact ⟨q, hmember, hprime, hmod, by omega, hfund, by omega⟩

theorem remove_root {p k q : ℕ} {T : Finset ℕ} (hq : q ∈ T) (hqpos : 0 < q)
    (hk : 1 ≤ k) (hpk : 3*k < p) (hroot : 3*q ∣ 2^p+1) (hcharge : 6 ∣ q+1)
    (balance : (2^p+1) * (∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    (∏ r ∈ T.erase q, (r+1)) ∣ 2^(p-3*k-1) * 3^(2*k-2) * (∏ r ∈ T.erase q, r) := by
  obtain ⟨s, hs⟩ := hroot
  obtain ⟨t, ht⟩ := hcharge
  rw [← Finset.mul_prod_erase T (fun r => r+1) hq,
    ← Finset.mul_prod_erase T (fun r => r) hq, hs, ht] at balance
  have powTwo : 2^(p-3*k) = 2 * 2^(p-3*k-1) := by
    nth_rw 1 [show p-3*k = 1 + (p-3*k-1) by omega]
    rw [pow_add, pow_one]
  have powThree : 9^k = 9 * 3^(2*k-2) := by
    calc (9:ℕ)^k = 3^(2*k) := by rw [pow_mul]; norm_num
         _ = 3^(2 + (2*k-2)) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  rw [powTwo, powThree] at balance
  refine ⟨s*t, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 18*q by positivity)
  calc
    18*q * (2^(p-3*k-1)*3^(2*k-2)*(∏ r ∈ T.erase q, r))
        = 2*2^(p-3*k-1)*(9*3^(2*k-2))*(q*∏ r ∈ T.erase q, r) := by ring
    _ = (3*q*s)*(6*t*∏ r ∈ T.erase q, (r+1)) := balance.symm
    _ = _ := by ring

/-- A window below the limiting ratio; all four parameters are integers. -/
theorem product_window {D x q A N : ℕ}
    (hx : 2*D ≤ x) (hq : 2*D ≤ q) (hD : 0 < D) (hN : 0 < N)
    (balance : (x+1)*(q+1)*A = x*q*N) :
    (D-1)*N ≤ D*A ∧ A < N := by
  have lower : (D-1)*((x+1)*(q+1)) ≤ D*(x*q) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_right q hx, Nat.mul_le_mul_right x hq]
  constructor
  · refine Nat.le_of_mul_le_mul_left (c := (x+1)*(q+1)) ?_ (by positivity)
    calc
      (x+1)*(q+1)*((D-1)*N) = ((D-1)*((x+1)*(q+1)))*N := by ring
      _ ≤ (D*(x*q))*N := Nat.mul_le_mul_right _ lower
      _ = D*(x*q*N) := by ring
      _ = (x+1)*(q+1)*(D*A) := by rw [← balance]; ring
  · by_contra! bad
    have hh := Nat.mul_le_mul_left ((x+1)*(q+1)) bad
    rw [balance] at hh
    have smaller : x*q < (x+1)*(q+1) := by nlinarith
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right smaller hN)) hh

/-- Extract the exact divisibility and the two inequalities used by a finite search. -/
theorem strip_to_window {D p k : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hsize : 2 < p) (hp3 : p % 3 = 2) (hk : 1 ≤ k)
    (hpk : 3*k < p) (hD : 0 < D) (hfar : D ≤ p)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (balance : (2^p+1) * (∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r)) :
    ∃ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ 2*p < q ∧
      ((∏ r ∈ T.erase q, (r+1)) ∣ 2^(p-3*k-1)*3^(2*k-2)*(∏ r ∈ T.erase q, r)) ∧
      (D-1)*(9^k*(∏ r ∈ T.erase q, r)) ≤ D*(8^k*(∏ r ∈ T.erase q,(r+1))) ∧
      8^k*(∏ r ∈ T.erase q, (r+1)) < 9^k*(∏ r ∈ T.erase q,r) := by
  obtain ⟨q, hq, hqp, hmod, hbig, hs, ht⟩ := marked_root hp hsize hp3 hT balance
  refine ⟨q, hq, hqp, hmod, hbig, remove_root hq hqp.pos hk hpk hs ht balance, ?_⟩
  have hpow : 2*D ≤ 2^p := calc
    2*D ≤ 2*p := Nat.mul_le_mul_left 2 hfar
    _ ≤ 2*2^(p-1) := Nat.mul_le_mul_left 2 (by have := (p-1).lt_two_pow_self; omega)
    _ = 2^p := by rw [← pow_succ']; congr 1; omega
  apply product_window (x := 2^p) (q := q) hpow (by omega) hD
  · apply Nat.mul_pos (by positivity)
    exact Finset.prod_pos fun r hr ↦ (hT r (Finset.mem_of_mem_erase hr)).1.pos
  · have powers : 2^(p-3*k) * 8^k = 2^p := by
      rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [← Finset.mul_prod_erase T (fun r => r+1) hq,
      ← Finset.mul_prod_erase T (fun r => r) hq] at balance
    calc
      (2^p+1)*(q+1)*(8^k*(∏ r ∈ T.erase q, (r+1))) =
          ((2^p+1)*((q+1)*(∏ r ∈ T.erase q, (r+1))))*8^k := by ring
      _ = (2^(p-3*k)*9^k*(q*(∏ r ∈ T.erase q, r)))*8^k := by rw [balance]
      _ = (2^(p-3*k)*8^k)*q*(9^k*(∏ r ∈ T.erase q, r)) := by ring
      _ = _ := by rw [powers]

end Erdos1052Root

#print axioms Erdos1052Root.strip_to_window
