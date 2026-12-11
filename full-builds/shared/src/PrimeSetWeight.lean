import Checkpoint

/-! Отношение произведений однозначно задаёт конечное множество нечётных простых. -/
namespace Erdos1052PrimeSetWeight

open Finset Erdos1052Fast

abbrev OddPrimes (S : Finset ℕ) := ∀ n ∈ S, n.Prime ∧ n ≠ 2

private theorem cross {A B : Finset ℕ} (a : OddPrimes A) (b : OddPrimes B)
    (eq : weight A = weight B) :
    (∏ r ∈ A, (r+1)) * (∏ r ∈ B, r) = (∏ r ∈ B, (r+1)) * (∏ r ∈ A, r) := by
  have form (S : Finset ℕ) : weight S =
      ((∏ r ∈ S, (r+1) : ℕ) : ℚ) / ((∏ r ∈ S, r : ℕ) : ℚ) := by
    simp [weight, Finset.prod_div_distrib]
  have pos (S : Finset ℕ) (h : OddPrimes S) : (0 : ℕ) < ∏ r ∈ S, r :=
    Finset.prod_pos fun r hr ↦ (h r hr).1.pos
  rw [form A, form B] at eq
  have z := (div_eq_div_iff (by exact_mod_cast (pos A a).ne')
    (by exact_mod_cast (pos B b).ne')).mp eq
  exact_mod_cast z

private theorem largest_mem {A B : Finset ℕ} (a : OddPrimes A) (b : OddPrimes B)
    (eq : weight A = weight B) {p : ℕ} (mem : p ∈ A) (largest : ∀ r ∈ A, r ≤ p) : p ∈ B := by
  have prime := (a p mem).1
  have gp : Prime p := Nat.prime_iff.mp prime
  have divides : p ∣ (∏ r ∈ B, (r+1)) * (∏ r ∈ A, r) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) mem) _
  rw [← cross a b eq] at divides
  rcases prime.dvd_mul.mp divides with left | right
  · obtain ⟨r, hr, div⟩ := (gp.dvd_finsetProd_iff (fun r : ℕ ↦ r+1)).mp left
    have ord := largest r hr
    have oddP := Nat.odd_iff.mp (prime.odd_of_ne_two (a p mem).2)
    have oddR := Nat.odd_iff.mp ((a r hr).1.odd_of_ne_two (a r hr).2)
    have size := prime.two_le
    have same := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero r) div (by omega)
    omega
  · obtain ⟨r, hr, div⟩ := (gp.dvd_finsetProd_iff (fun r : ℕ ↦ r)).mp right
    have same := (Nat.prime_dvd_prime_iff_eq prime (b r hr).1).mp div
    exact same ▸ hr

private theorem subset_of_equal {A B : Finset ℕ} (a : OddPrimes A) (b : OddPrimes B)
    (eq : weight A = weight B) : A ⊆ B := by
  classical
  let I := A ∩ B
  let L := A \ I
  let R := B \ I
  have l : OddPrimes L := fun n hn ↦ a n (mem_sdiff.mp hn).1
  have r : OddPrimes R := fun n hn ↦ b n (mem_sdiff.mp hn).1
  have subA : I ⊆ A := inter_subset_left
  have subB : I ⊆ B := inter_subset_right
  have positive : 0 < weight I := by
    apply Finset.prod_pos
    intro q hq
    have pos : (0 : ℚ) < q := by exact_mod_cast (a q (subA hq)).1.pos
    exact div_pos (by linarith) pos
  have cancel : weight L = weight R := by
    apply mul_right_cancel₀ positive.ne'
    exact (Finset.prod_sdiff subA).trans (eq.trans (Finset.prod_sdiff subB).symm)
  intro q hq
  by_contra absent
  have nonempty : L.Nonempty :=
    ⟨q, mem_sdiff.mpr ⟨hq, fun h ↦ absent (mem_inter.mp h).2⟩⟩
  let p := L.max' nonempty
  have lp : p ∈ L := L.max'_mem nonempty
  have rp : p ∈ R := largest_mem l r cancel lp (fun n hn ↦ L.le_max' n hn)
  exact (mem_sdiff.mp lp).2 (mem_inter.mpr ⟨(mem_sdiff.mp lp).1, (mem_sdiff.mp rp).1⟩)

theorem eq_of_weight {A B : Finset ℕ} (a : OddPrimes A) (b : OddPrimes B)
    (eq : weight A = weight B) : A = B :=
  Finset.Subset.antisymm (subset_of_equal a b eq) (subset_of_equal b a eq.symm)

theorem prefix_of_ratio {U X Y : Finset ℕ} {K H D : ℕ} {s : SearchState} (C : Problem U K H D)
    (rep : Represents U X s) (primes : OddPrimes Y) (ratio : weight Y = (s.num : ℚ)/s.den) :
    X = Y :=
  eq_of_weight (fun p hp ↦ C.forest.hP p (rep.included hp)) primes (rep.ratio.trans ratio.symm)

end Erdos1052PrimeSetWeight

#print axioms Erdos1052PrimeSetWeight.eq_of_weight
#print axioms Erdos1052PrimeSetWeight.prefix_of_ratio
