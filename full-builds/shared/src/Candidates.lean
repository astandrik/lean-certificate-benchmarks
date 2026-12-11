import TailWeight

/-!
Полнота генератора для конечного интервала. Разложение на степени 2, 3 и открытые простые
использует идею `cand_mem` из Left to Solve, PR #66948 (Apache-2.0).
-/

namespace Erdos1052Tail

/-- У постороннего члена, все дети которого лежат в префиксе, дети открыты и входят по одному. -/
theorem candidate_factors {U X : Finset ℕ} {y b : ℕ} (C : Forest U) (hX : X ⊆ U)
    (hy : y ∈ U \ X) (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hchildren : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ y + 1 → c ∈ X)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) :
    ∃ (i j : ℕ) (S : Finset ℕ), 0 < i ∧ j ≤ b ∧ S ⊆ openMembers X ∧
      y + 1 = 2 ^ i * 3 ^ j * ∏ c ∈ S, c := by
  obtain ⟨hyU, hyX⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hyp, hy2⟩ := C.hP y hyU
  have hodd := Nat.odd_iff.mp (hyp.odd_of_ne_two hy2)
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := y + 1)
    (Nat.succ_ne_zero y) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ y + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hdistinct : ∀ c : ℕ, c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c hcd ↦
    ⟨fun h2 ↦ hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun h3 ↦ hd (h3 ▸ hcd)⟩
  have hsquare : Squarefree d := Nat.squarefree_iff_prime_squarefree.mpr fun c hc hcc ↦ by
    obtain ⟨hc2, hc3⟩ := hdistinct c ((dvd_mul_right c c).trans hcc)
    exact hsq c hc hc2 hc3 (hcc.trans hdvd)
  have hsub : d.primeFactors ⊆ openMembers X := by
    intro c hc
    have hp := Nat.prime_of_mem_primeFactors hc
    have hd' := Nat.dvd_of_mem_primeFactors hc
    obtain ⟨hc2, hc3⟩ := hdistinct c hd'
    have hcy := hd'.trans hdvd
    refine mem_openMembers (hchildren c hp hc2 hc3 hcy) fun x hx hcx ↦ ?_
    exact hyX ((C.s3 c hp hc2 hc3 y hyU x (hX hx) hcy hcx) ▸ hx)
  have hi : 0 < i := by
    by_contra h
    rw [show i = 0 by omega, pow_zero, one_mul] at hiu
    exact hu ⟨(y + 1) / 2, by omega⟩
  have hjpow : 3 ^ j ∣ y + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hj := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mp hjpow
  have hbudget := Finset.single_le_sum (s := U \ X) (f := fun q ↦ (q + 1).factorization 3)
    (fun _ _ ↦ Nat.zero_le _) hy
  refine ⟨i, j, d.primeFactors, hi, hj.trans (hbudget.trans hb), hsub, ?_⟩
  rw [Nat.prod_primeFactors_of_squarefree hsquare, hiu, hjd, Nat.mul_assoc]

/-- Все произведения подмножеств списка. Для пустого подмножества получается единица. -/
def families : List ℕ → List ℕ
  | [] => [1]
  | c :: cs =>
    let rest := families cs
    rest ++ rest.map (fun d ↦ c * d)

theorem prod_mem_families {S : Finset ℕ} {O : List ℕ} (h : S ⊆ O.toFinset) :
    (∏ c ∈ S, c) ∈ families O := by
  induction O generalizing S with
  | nil =>
    have hS : S = ∅ := by simpa using h
    simp [families, hS]
  | cons x xs ih =>
    by_cases hx : x ∈ S
    · have hs : S.erase x ⊆ xs.toFinset := by
        intro c hc
        have hm := List.mem_toFinset.mp (h (Finset.mem_of_mem_erase hc))
        rcases List.mem_cons.mp hm with he | he
        · exact (Finset.ne_of_mem_erase hc he).elim
        · exact List.mem_toFinset.mpr he
      rw [← Finset.mul_prod_erase S (fun c ↦ c) hx]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih hs, rfl⟩)
    · have hs : S ⊆ xs.toFinset := by
        intro c hc
        rcases List.mem_cons.mp (List.mem_toFinset.mp (h hc)) with he | he
        · exact (hx (he ▸ hc)).elim
        · exact List.mem_toFinset.mpr he
      exact List.mem_append_left _ (ih hs)

/-- Кандидаты в замкнутом интервале `[lo,cap]`. Простоту можно проверять отдельным фильтром. -/
def candidateValues (O : List ℕ) (b lo cap : ℕ) : List ℕ :=
  ((families O).flatMap (fun d ↦ (List.range (b + 1)).flatMap (fun j ↦
    (List.range (cap + 1).log2).map (fun z ↦ 2 ^ (z + 1) * 3 ^ j * d - 1)))).filter
      (fun y ↦ decide (lo ≤ y ∧ y ≤ cap))

theorem mem_candidateValues_of_factors {O : List ℕ} {b lo cap y i j : ℕ} {S : Finset ℕ}
    (hlo : lo ≤ y) (hcap : y ≤ cap) (hi : 0 < i) (hj : j ≤ b) (hS : S ⊆ O.toFinset)
    (hy : y + 1 = 2 ^ i * 3 ^ j * ∏ c ∈ S, c) : y ∈ candidateValues O b lo cap := by
  have hpow : 2 ^ i ∣ y + 1 := ⟨3 ^ j * ∏ c ∈ S, c, by rw [hy, Nat.mul_assoc]⟩
  have hiCap : i ≤ (cap + 1).log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num)
      ((Nat.le_of_dvd (Nat.succ_pos y) hpow).trans (by omega))
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_, prod_mem_families hS, List.mem_flatMap.mpr
    ⟨j, List.mem_range.mpr (by omega), List.mem_map.mpr
    ⟨i - 1, List.mem_range.mpr (by omega), ?_⟩⟩⟩, by simp [hlo, hcap]⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i), ← hy]
  omega

/-- Генератор покрывает минимальный член хвоста при соблюдении обеих границ интервала. -/
theorem min_mem_candidateValues {U X : Finset ℕ} {y b lo cap : ℕ} {O : List ℕ}
    (C : Forest U) (hX : X ⊆ U) (hy : y ∈ U \ X)
    (hmin : ∀ q ∈ U \ X, y ≤ q) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) (hO : openMembers X ⊆ O.toFinset) :
    y ∈ candidateValues O b lo cap := by
  obtain ⟨hyp, hy2⟩ := C.hP y (Finset.mem_sdiff.mp hy).1
  have hchildren : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ y + 1 → c ∈ X := by
    intro c hc h2 h3 hcy
    have hcU := C.s1 c hc h2 h3 y (Finset.mem_sdiff.mp hy).1 hcy
    have hdist := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc h2 hyp hy2 hcy
    by_contra hn
    have hle := hmin c (Finset.mem_sdiff.mpr ⟨hcU, hn⟩)
    have hp := hc.two_le
    omega
  obtain ⟨i, j, S, hi, hj, hS, he⟩ := candidate_factors C hX hy hsq hchildren hb
  exact mem_candidateValues_of_factors hlo hcap hi hj (hS.trans hO) he

end Erdos1052Tail

#print axioms Erdos1052Tail.candidate_factors
#print axioms Erdos1052Tail.prod_mem_families
#print axioms Erdos1052Tail.min_mem_candidateValues
