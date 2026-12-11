import Candidates
import ResidualFrontier

/-!
Кандидаты из ограниченных произведений подмножеств и активного окна степеней двойки.
Таблица малых простых и доказательство модульного возведения взяты из адаптации PR #66948.
-/

namespace Erdos1052Tail

/-- Произведения подмножеств, не превосходящие остаточного предела. -/
def boundedFamilies : List ℕ → ℕ → List ℕ
  | [], bound => if 0 < bound then [1] else []
  | c :: cs, bound =>
    if bound = 0 then [] else
      boundedFamilies cs bound ++
        (if 0 < c ∧ c ≤ bound then (boundedFamilies cs (bound / c)).map (fun d ↦ c * d) else [])

theorem prod_mem_boundedFamilies {O : List ℕ} {S : Finset ℕ} {bound : ℕ}
    (hsub : S ⊆ O.toFinset) (hpos : ∀ c ∈ S, 0 < c) (hbound : (∏ c ∈ S, c) ≤ bound) :
    (∏ c ∈ S, c) ∈ boundedFamilies O bound := by
  induction O generalizing S bound with
  | nil =>
    have hs : S = ∅ := by simpa using hsub
    subst S
    simp only [Finset.prod_empty] at hbound ⊢
    simp [boundedFamilies, show 0 < bound by omega]
  | cons c cs ih =>
    have hb := (Finset.prod_pos hpos).trans_le hbound
    simp only [boundedFamilies, if_neg (Nat.ne_of_gt hb), List.mem_append]
    by_cases hc : c ∈ S
    · have hs : S.erase c ⊆ cs.toFinset := by
        intro x hx
        rcases List.mem_cons.mp (List.mem_toFinset.mp (hsub (Finset.mem_of_mem_erase hx))) with he | he
        · exact (Finset.ne_of_mem_erase hx he).elim
        · exact List.mem_toFinset.mpr he
      have hspos : ∀ x ∈ S.erase c, 0 < x := fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)
      have heqp := Finset.mul_prod_erase S (fun x ↦ x) hc
      have hcb : c ≤ bound := (Nat.le_mul_of_pos_right c (Finset.prod_pos hspos)).trans
        (heqp ▸ hbound)
      have hrest : (∏ x ∈ S.erase c, x) ≤ bound / c := by
        apply (Nat.le_div_iff_mul_le (hpos c hc)).mpr
        simpa only [Nat.mul_comm _ c, heqp] using hbound
      right
      rw [if_pos ⟨hpos c hc, hcb⟩]
      exact List.mem_map.mpr ⟨_, ih hs hspos hrest, heqp⟩
    · left
      apply ih _ hpos hbound
      intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp (hsub hx)) with he | he
      · exact (hc (he ▸ hx)).elim
      · exact List.mem_toFinset.mpr he

/-- Двоично-байтовое модульное возведение, вычислимое также вне ядра. -/
def fastPowMod (m base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => ((fastPowMod m base f (e / 256)) ^ 256 * base ^ (e % 256)) % m

theorem fastPowMod_eq (m base f e : ℕ) :
    fastPowMod m base f e = ResidualFrontier.powModF m f base e := by
  induction f generalizing e with
  | zero => rfl
  | succ f ih =>
    change ((fastPowMod m base f (e / 256)) ^ 256 * base ^ (e % 256)) % m =
      ((ResidualFrontier.powModF m f base (e / 256)) ^ 256 * base ^ (e % 256)) % m
    rw [ih]

def forbidden : List ℕ := [3, 7, 17, 67, 83, 331, 661]

/-- Выше границы арифметического сертификата Ферма значение остаётся кандидатом. -/
def keepCandidate (y : ℕ) : Bool :=
  if y ∈ forbidden then false else
  if 2 ^ 128 ≤ y then true else
  if y ≤ 997 then decide (2 ≤ y) &&
    !([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun c ↦ decide (1 < c ∧ c < y ∧ c ∣ y)))
  else Nat.beq (y % 2) 1 && Nat.beq (Nat.gcd y ResidualFrontier.PR) 1 &&
    (if y ≤ 1000000 then true else Nat.beq (fastPowMod y 3 16 (y - 1)) 1)

theorem keepCandidate_of_prime {y : ℕ} (hp : y.Prime) (hOK : y ∉ forbidden) :
    keepCandidate y = true := by
  rw [keepCandidate, if_neg hOK]
  split_ifs with hbig hsmall hmid
  · rfl
  · have ht : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any
        (fun c ↦ decide (1 < c ∧ c < y ∧ c ∣ y)) = false := by
      simp only [List.any_eq_false]
      intro c _ hh
      have hh := of_decide_eq_true hh
      rcases (Nat.dvd_prime hp).mp hh.2.2 with he | he <;> omega
    rw [ht]
    simp [hp.two_le]
  all_goals
    have hy2 : y % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hc : Nat.gcd y ResidualFrontier.PR = 1 := by
      apply Nat.Prime.coprime_iff_not_dvd hp |>.mpr
      rw [ResidualFrontier.PR_eq]
      intro hd
      obtain ⟨q, hq, hyq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
      have hle := Nat.le_of_dvd (ResidualFrontier.PL_pos q hq) hyq
      have hlim := ResidualFrontier.PL_le q hq
      omega
    simp only [hy2, hc, show Nat.beq 1 1 = true by rfl, Bool.true_and]
  have hsmallPow : y - 1 < 256 ^ 16 := by
    have : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
    omega
  have hcop : Nat.Coprime 3 y := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hf
  have he : 3 ^ (y - 1) % y = 1 := (show 3 ^ (y - 1) % y = 1 % y from hf).trans (Nat.mod_eq_of_lt hp.one_lt)
  rw [fastPowMod_eq, ResidualFrontier.powModF_eq y 16 3 (y - 1) hsmallPow, he]
  rfl

/-- Выдать прошедшие фильтр предшественники последовательных удвоений `z`. -/
def doubleWindow (z : ℕ) : ℕ → List ℕ
  | 0 => []
  | f + 1 =>
    let tail := doubleWindow (2 * z) f
    if keepCandidate (z - 1) then (z - 1) :: tail else tail

theorem mem_doubleWindow {z f k : ℕ} (hk : k < f) (hgood : keepCandidate (z * 2 ^ k - 1)) :
    z * 2 ^ k - 1 ∈ doubleWindow z f := by
  induction f generalizing z k with
  | zero => omega
  | succ f ih =>
    rcases k with _ | k
    · have hstart : keepCandidate (z - 1) = true := by simpa using hgood
      simp [doubleWindow, hstart]
    · have he : (2 * z) * 2 ^ k = z * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have htail := ih (z := 2 * z) (k := k) (by omega) (by rwa [he])
      rw [he] at htail
      rw [doubleWindow]
      split_ifs <;> simp [htail]

/-- Первый и последний показатель вычисляются двоичными логарифмами по текущему окну. -/
def familyWindow (w lo cap : ℕ) : List ℕ :=
  let first := (lo / w).log2 + 1
  let last := ((cap + 1) / w).log2
  doubleWindow (2 ^ first * w) (last + 1 - first)

theorem mem_familyWindow {w lo cap i y : ℕ} (hw : 0 < w) (hi : 0 < i)
    (he : y + 1 = 2 ^ i * w) (hlo : lo ≤ y) (hcap : y ≤ cap) (hgood : keepCandidate y) :
    y ∈ familyWindow w lo cap := by
  let first := (lo / w).log2 + 1
  let last := ((cap + 1) / w).log2
  have hf : first ≤ i := by
    have hlt : lo / w < 2 ^ i := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    have hh := Nat.log_lt_of_lt_pow' (by omega : i ≠ 0) hlt
    simpa [first, Nat.log2_eq_log_two] using Nat.succ_le_of_lt hh
  have hl : i ≤ last := by
    have hle : 2 ^ i ≤ (cap + 1) / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    simpa [last, Nat.log2_eq_log_two] using Nat.le_log_of_pow_le (by norm_num : 1 < 2) hle
  have hcomp : 2 ^ first * w * 2 ^ (i - first) = y + 1 := by
    rw [Nat.mul_right_comm, ← pow_add, Nat.add_sub_of_le hf, ← he]
  have hsub : 2 ^ first * w * 2 ^ (i - first) - 1 = y := by omega
  have hm := mem_doubleWindow (z := 2 ^ first * w) (f := last + 1 - first) (k := i - first)
    (by omega) (by rwa [hsub])
  rwa [hsub] at hm

/-- Новый список сначала отсекает большие нечётные множители, затем проверяет только активные удвоения. -/
def fastCandidates (O : List ℕ) (b lo cap : ℕ) : List ℕ :=
  let lim := (cap + 1) / 2
  (boundedFamilies O lim).flatMap (fun d ↦ (List.range (b + 1)).flatMap (fun j ↦
    let w := 3 ^ j * d
    if w ≤ lim then familyWindow w lo cap else []))

/-- Кандидат с заданным разложением проходит обе отсечки и обоснованный фильтр простоты. -/
theorem mem_fastCandidates_of_factors {O : List ℕ} {b lo cap y i j : ℕ} {S : Finset ℕ}
    (hp : y.Prime) (hOK : y ∉ forbidden) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hi : 0 < i) (hj : j ≤ b) (hS : S ⊆ O.toFinset) (hpos : ∀ c ∈ S, 0 < c)
    (he : y + 1 = 2 ^ i * 3 ^ j * ∏ c ∈ S, c) : y ∈ fastCandidates O b lo cap := by
  let d := ∏ c ∈ S, c
  have hd : 0 < d := Finset.prod_pos hpos
  have hw : 0 < 3 ^ j * d := Nat.mul_pos (by positivity) hd
  have hew : y + 1 = 2 ^ i * (3 ^ j * d) := by simpa [d, Nat.mul_assoc] using he
  have htwo : 2 ≤ 2 ^ i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i)
  have hwlim : 3 ^ j * d ≤ (cap + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have ht := Nat.mul_le_mul_right (3 ^ j * d) htwo
    rw [← hew] at ht
    omega
  have hdlim : d ≤ (cap + 1) / 2 :=
    (Nat.le_mul_of_pos_left d (by positivity : 0 < (3 : ℕ) ^ j)).trans hwlim
  unfold fastCandidates
  refine List.mem_flatMap.mpr ⟨d, prod_mem_boundedFamilies hS hpos hdlim,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  simp only [if_pos hwlim]
  exact mem_familyWindow hw hi hew hlo hcap (keepCandidate_of_prime hp hOK)

/-- Любая вершина с известными детьми попадает в список, даже когда она не наименьшая. -/
theorem mem_fastCandidates_of_children {U X : Finset ℕ} {y b lo cap : ℕ} {O : List ℕ}
    (C : Forest U) (hX : X ⊆ U) (hy : y ∈ U \ X) (hOK : y ∉ forbidden)
    (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hchildren : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ y + 1 → c ∈ X)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) (hO : openMembers X ⊆ O.toFinset) :
    y ∈ fastCandidates O b lo cap := by
  obtain ⟨i, j, S, hi, hj, hS, he⟩ := candidate_factors C hX hy hsq hchildren hb
  have hpos : ∀ c ∈ S, 0 < c := fun c hc ↦
    (C.hP c (hX (Finset.mem_filter.mp (hS hc)).1)).1.pos
  exact mem_fastCandidates_of_factors (C.hP y (Finset.mem_sdiff.mp hy).1).1 hOK hlo hcap hi hj
    (hS.trans hO) hpos he

/-- Наименьшая вершина в хвосте автоматически имеет все свои простые дочерние вершины в префиксе. -/
theorem min_mem_fastCandidates {U X : Finset ℕ} {y b lo cap : ℕ} {O : List ℕ}
    (C : Forest U) (hX : X ⊆ U) (hy : y ∈ U \ X) (hmin : ∀ q ∈ U \ X, y ≤ q)
    (hOK : y ∉ forbidden) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) (hO : openMembers X ⊆ O.toFinset) :
    y ∈ fastCandidates O b lo cap := by
  apply mem_fastCandidates_of_children C hX hy hOK hlo hcap hsq _ hb hO
  intro c hc h2 h3 hcy
  obtain ⟨hyp, hy2⟩ := C.hP y (Finset.mem_sdiff.mp hy).1
  have hcU := C.s1 c hc h2 h3 y (Finset.mem_sdiff.mp hy).1 hcy
  have hdist := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc h2 hyp hy2 hcy
  by_contra hn
  have hle := hmin c (Finset.mem_sdiff.mpr ⟨hcU, hn⟩)
  have hp := hc.two_le
  omega

end Erdos1052Tail

#print axioms Erdos1052Tail.mem_fastCandidates_of_children
#print axioms Erdos1052Tail.min_mem_fastCandidates
