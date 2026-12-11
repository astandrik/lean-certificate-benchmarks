import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-!
Оценка произведения над хвостом конечного множества простых.
Использованы леммы @adammcarter о цепях и произведении мерсенновых множителей,
а также доказательство `low_kill` @aroth01 в версии Left to Solve, PR #66948 (Apache-2.0).
-/

namespace Erdos1052Tail

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Простые делители, отличные от 2 и 3, остаются в множестве и имеют не более одного родителя. -/
structure Forest (P : Finset ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P,
    c ∣ p + 1 → c ∣ p' + 1 → p = p'

/-- Из делимости остаточного произведения следует замкнутость и единственность родителей. -/
theorem forest_and_squarefree_of_dvd {P : Finset ℕ} {a b : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ b * ∏ p ∈ P, p) :
    Forest P ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) := by
  obtain ⟨w, hw⟩ := hdiv
  have hs : ∀ c : ℕ, c.Prime → c ∣ 2 ^ a * 3 ^ b → c ∈ ({2, 3} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h3
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      simp [he]
  have he : (2 ^ 0 + 1) * w * (∏ p ∈ P, (p + 1)) =
      2 ^ (0 + 1) * (2 ^ a * 3 ^ b) * (∏ p ∈ P, p) := by
    norm_num only [pow_zero, Nat.reduceAdd, pow_one]
    nlinarith only [hw]
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hs he
  refine ⟨⟨hP, ?_, ?_⟩, ?_⟩ <;> intro c hc h2 h3
  · exact h.1 c hc h2 (by simp [h2, h3])
  · exact h.2.2.1 c hc h2 (by simp [h2, h3])
  · exact h.2.2.2.2.2.1 c hc h2 (by simp [h2, h3])

theorem Forest.of_dvd {P : Finset ℕ} {a b : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ b * ∏ p ∈ P, p) : Forest P :=
  (forest_and_squarefree_of_dvd hP hdiv).1

/-- Показатель любой простой метки больше 3 в одном преемнике не превышает единицу. -/
theorem successor_squarefree_of_dvd {P : Finset ℕ} {a b : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ b * ∏ p ∈ P, p) :
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1 :=
  (forest_and_squarefree_of_dvd hP hdiv).2

/-- Когда `3 ∉ P`, всё поступление троек в остаточное произведение ограничено `b`. -/
theorem ternary_ledger_of_dvd {P : Finset ℕ} {a b : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ b * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ b := by
  have hnum : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.succ_ne_zero p
  have hden : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hP p hp).1.ne_zero
  have hthree : ¬ 3 ∣ ∏ p ∈ P, p := by
    intro hd
    obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p).symm
  have hsm : (2 : ℕ) ^ a * 3 ^ b ≠ 0 := by positivity
  have hv := (Nat.factorization_le_iff_dvd hnum (mul_ne_zero hsm hden)).mpr hdiv 3
  simpa [Nat.factorization_prod_apply (fun p (_ : p ∈ P) ↦ Nat.succ_ne_zero p),
    Nat.factorization_mul hsm hden,
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ a ≠ 0) (by positivity : (3 : ℕ) ^ b ≠ 0),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hthree,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] using hv

/-- Простые префикса, пока не использованные как делитель `x + 1` внутри префикса. -/
def openMembers (X : Finset ℕ) : Finset ℕ := X.filter (fun c ↦ ∀ x ∈ X, ¬ c ∣ x + 1)

theorem mem_openMembers {X : Finset ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) :
    c ∈ openMembers X := Finset.mem_filter.mpr ⟨hc, h⟩

/-- Вес оставшихся простых через границу, число открытых членов и остаток троичной суммы. -/
theorem tail_weight_le {P X : Finset ℕ} {N b : ℕ} (C : Forest P) (hXP : X ⊆ P)
    (hN5 : 5 ≤ N) (hQN : ∀ q ∈ P \ X, N ≤ q)
    (hb : ∑ q ∈ P \ X, (q + 1).factorization 3 ≤ b) :
    (∏ q ∈ P \ X, (1 + 1 / (q : ℚ))) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((openMembers X).card + b) *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ (P \ X), q ∈ P := fun q hq => (Finset.mem_sdiff.mp hq).1
  have hQX : ∀ q ∈ (P \ X), q ∉ X := fun _ hq => (Finset.mem_sdiff.mp hq).2
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ (P \ X), g q ∈ (P \ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P \ X).card
    (P \ X) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P \ X).filter (fun q => g q ∉ (P \ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ (P \ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ (P \ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ openMembers X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_sdiff.mpr ⟨hcP, hcX⟩)
    refine mem_openMembers hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (openMembers X).card := by
    refine Finset.card_le_card_of_injOn g (t := openMembers X) ?_ ?_
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (hA q hqR h1)
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- Каждому такому листу соответствует хотя бы одна тройка в остаточном бюджете.
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ b := by
    have hsub : (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1) ⊆ (P \ X) :=
      fun q hq => hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card
        = ∑ _q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 :=
          Finset.sum_le_sum fun q hq => Nat.one_le_of_lt
            (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ (P \ X), (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ b := hb
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (openMembers X).card := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((openMembers X).card + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    exact mul_le_mul hprodA
      (mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _))
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  exact hpath.trans hRbound

end Erdos1052Tail

#print axioms Erdos1052Tail.Forest.of_dvd
#print axioms Erdos1052Tail.successor_squarefree_of_dvd
#print axioms Erdos1052Tail.ternary_ledger_of_dvd
#print axioms Erdos1052Tail.tail_weight_le
