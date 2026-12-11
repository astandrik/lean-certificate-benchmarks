import PaletteTiles
import ResidualPalette
import FastCandidates
import PruneAt
import Input
import Engine
import StateBounds
import BenchSmall
import BenchJoined

/-!
Независимый от большой факторной таблицы итог для единой 396-компонентной `ResidualPalette`.
Численная часть использует PaletteNumeric и KernelSort. Общие доказательства для передаваемого
фильтра выделены из CoveredCandidates и PruneWith, структурный перебор из PruneAt.
Библиотека кандидатов основывается на материалах Left to Solve, PR #66948, Apache-2.0.
Три замкнутых результата в конце относятся только к указанным поддеревьям k=4.
-/

namespace PaletteGeneric

open Finset Erdos1052Tail Erdos1052Fast Erdos1052Frontier

def PrimeFilter (keep : ℕ → Bool) : Prop := ∀ {y : ℕ}, y.Prime → y ∉ forbidden → keep y = true

/-- Выдать прошедшие фильтр предшественники последовательных удвоений `z`. -/
def doubleWindowWith (keep : ℕ → Bool) (z : ℕ) : ℕ → List ℕ
  | 0 => []
  | f + 1 =>
    let tail := doubleWindowWith keep (2 * z) f
    if keep (z - 1) then (z - 1) :: tail else tail

theorem mem_doubleWindowWith {keep : ℕ → Bool} {z f k : ℕ} (hk : k < f) (hgood : keep (z * 2 ^ k - 1)) :
    z * 2 ^ k - 1 ∈ doubleWindowWith keep z f := by
  induction f generalizing z k with
  | zero => omega
  | succ f ih =>
    rcases k with _ | k
    · have hstart : keep (z - 1) = true := by simpa using hgood
      simp [doubleWindowWith, hstart]
    · have he : (2 * z) * 2 ^ k = z * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have htail := ih (z := 2 * z) (k := k) (by omega) (by rwa [he])
      rw [he] at htail
      rw [doubleWindowWith]
      split_ifs <;> simp [htail]

/-- Первый и последний показатель вычисляются двоичными логарифмами по текущему окну. -/
def familyWindowWith (keep : ℕ → Bool) (w lo cap : ℕ) : List ℕ :=
  let first := (lo / w).log2 + 1
  let last := ((cap + 1) / w).log2
  doubleWindowWith keep (2 ^ first * w) (last + 1 - first)

theorem mem_familyWindowWith {keep : ℕ → Bool} {w lo cap i y : ℕ} (hw : 0 < w) (hi : 0 < i)
    (he : y + 1 = 2 ^ i * w) (hlo : lo ≤ y) (hcap : y ≤ cap) (hgood : keep y) :
    y ∈ familyWindowWith keep w lo cap := by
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
  have hm := mem_doubleWindowWith (keep := keep) (z := 2 ^ first * w) (f := last + 1 - first) (k := i - first)
    (by omega) (by rwa [hsub])
  rwa [hsub] at hm

/-- Новый список сначала отсекает большие нечётные множители, затем проверяет только активные удвоения. -/
def candidatesWith (keep : ℕ → Bool) (O : List ℕ) (b lo cap : ℕ) : List ℕ :=
  let lim := (cap + 1) / 2
  (boundedFamilies O lim).flatMap (fun d ↦ (List.range (b + 1)).flatMap (fun j ↦
    let w := 3 ^ j * d
    if w ≤ lim then familyWindowWith keep w lo cap else []))

/-- Кандидат с заданным разложением проходит обе отсечки и обоснованный фильтр простоты. -/
theorem mem_candidatesWith_of_factors {keep : ℕ → Bool} (hkeep : PrimeFilter keep) {O : List ℕ} {b lo cap y i j : ℕ} {S : Finset ℕ}
    (hp : y.Prime) (hOK : y ∉ forbidden) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hi : 0 < i) (hj : j ≤ b) (hS : S ⊆ O.toFinset) (hpos : ∀ c ∈ S, 0 < c)
    (he : y + 1 = 2 ^ i * 3 ^ j * ∏ c ∈ S, c) : y ∈ candidatesWith keep O b lo cap := by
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
  unfold candidatesWith
  refine List.mem_flatMap.mpr ⟨d, prod_mem_boundedFamilies hS hpos hdlim,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  simp only [if_pos hwlim]
  exact mem_familyWindowWith (keep := keep) hw hi hew hlo hcap (hkeep hp hOK)

/-- Любая вершина с известными детьми попадает в список, даже когда она не наименьшая. -/
theorem mem_candidatesWith_of_children {keep : ℕ → Bool} (hkeep : PrimeFilter keep) {U X : Finset ℕ} {y b lo cap : ℕ} {O : List ℕ}
    (C : Forest U) (hX : X ⊆ U) (hy : y ∈ U \ X) (hOK : y ∉ forbidden)
    (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hchildren : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ y + 1 → c ∈ X)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) (hO : openMembers X ⊆ O.toFinset) :
    y ∈ candidatesWith keep O b lo cap := by
  obtain ⟨i, j, S, hi, hj, hS, he⟩ := candidate_factors C hX hy hsq hchildren hb
  have hpos : ∀ c ∈ S, 0 < c := fun c hc ↦
    (C.hP c (hX (Finset.mem_filter.mp (hS hc)).1)).1.pos
  exact mem_candidatesWith_of_factors (keep := keep) hkeep (C.hP y (Finset.mem_sdiff.mp hy).1).1 hOK hlo hcap hi hj
    (hS.trans hO) hpos he

/-- Наименьшая вершина в хвосте автоматически имеет все свои простые дочерние вершины в префиксе. -/
theorem min_mem_candidatesWith {keep : ℕ → Bool} (hkeep : PrimeFilter keep) {U X : Finset ℕ} {y b lo cap : ℕ} {O : List ℕ}
    (C : Forest U) (hX : X ⊆ U) (hy : y ∈ U \ X) (hmin : ∀ q ∈ U \ X, y ≤ q)
    (hOK : y ∉ forbidden) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y + 1)
    (hb : ∑ q ∈ U \ X, (q + 1).factorization 3 ≤ b) (hO : openMembers X ⊆ O.toFinset) :
    y ∈ candidatesWith keep O b lo cap := by
  apply mem_candidatesWith_of_children (keep := keep) hkeep C hX hy hOK hlo hcap hsq _ hb hO
  intro c hc h2 h3 hcy
  obtain ⟨hyp, hy2⟩ := C.hP y (Finset.mem_sdiff.mp hy).1
  have hcU := C.s1 c hc h2 h3 y (Finset.mem_sdiff.mp hy).1 hcy
  have hdist := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc h2 hyp hy2 hcy
  by_contra hn
  have hle := hmin c (Finset.mem_sdiff.mpr ⟨hcU, hn⟩)
  have hp := hc.two_le
  omega


/-- Достаточно покрыть все терминальные вершины в проверяемом интервале. -/
theorem guaranteed_prune_lt_on {U X : Finset ℕ} {K H D y lo cap cut margin wt : ℕ}
    {s : SearchState} {xs : List ℕ} (C : Problem U K H D) (h : Represents U X s)
    (_hy : y ∈ U \ X) (least : ∀ r ∈ U \ X, y ≤ r) (hlo : lo ≤ y) (hwt : 0 < wt)
    (hgap : let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
      (margin:ℚ)/wt ≤ (L-weight X)/L)
    (knownTerminal : ∀ r ∈ tips U X, lo ≤ r → r ≤ cap → r ∈ xs)
    (kill : suffixUpper s.opens s.budget cap cut (xs.filter (fun z ↦ cut ≤ z)) * wt <
        margin * suffixScale) : y < cut := by
  classical
  by_contra hn
  have hcy : cut ≤ y := le_of_not_gt hn
  let high := xs.filter (fun z ↦ cut ≤ z)
  let T := tips U X
  let A := T.filter (fun r ↦ (tipTag s.opens r).isSome)
  let J := T \ A
  let B := J.filter (fun r ↦ 3 ∣ r+1)
  let M := J \ B
  let f := fun r : ℕ ↦ (2:ℚ)/((r:ℚ)+1)
  let base := tipCharge (cap+1)
  let tau := markThreshold s.opens s.budget base high
  have TQ : T ⊆ U \ X := Finset.filter_subset _ _
  have TU : T ⊆ U := fun r h ↦ (Finset.mem_sdiff.mp (TQ h)).1
  have AT : A ⊆ T := Finset.filter_subset _ _
  have JT : J ⊆ T := Finset.sdiff_subset
  have BJ : B ⊆ J := Finset.filter_subset _ _
  have MJ : M ⊆ J := Finset.sdiff_subset
  have h3 : ∀ r ∈ U, r ≠ 3 := fun r hr ↦ by have := (C.allow r hr).1; omega
  have known (r : ℕ) (hr : r ∈ T) (rcap : r ≤ cap) : r ∈ high := by
    have qr := TQ hr
    exact List.mem_filter.mpr ⟨knownTerminal r hr (hlo.trans (least r qr)) rcap,
      decide_eq_true (hcy.trans (least r qr))⟩
  have jnone (r : ℕ) (hr : r ∈ J) : tipTag s.opens r = none := by
    cases eq : tipTag s.opens r with
    | none => rfl
    | some c =>
      exact ((Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨JT hr,by simp [eq]⟩)).elim
  have ar := charge_open_class (A:=A) (cap:=cap) (high:=high) C.forest h3 h.included
    (AT.trans TU) h.labels (fun r hr ↦ (Finset.mem_filter.mp hr).2)
    (fun r hr ↦ known r (AT hr))
  have cardB := marked_card_le ((BJ.trans JT).trans TQ)
    (fun r (hr : r ∈ B) ↦ (Finset.mem_filter.mp hr).2) h.remaining
  have br := charge_mark_class (M:=B) (O:=s.opens) (high:=high) (cap:=cap) (tau:=tau)
    cardB (le_max_left _ _) (fun r hr ↦ by
      simp [chargedMark,jnone r (BJ hr),Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hr).2])
    (fun r hr ↦ known r (JT (BJ hr)))
  have mr := charge_mer_class (M:=M) (cut:=cut)
    (fun r hr ↦ (C.forest.hP r (TU (JT (MJ hr)))).1)
    (fun r hr ↦ tip_allowed C (TU (JT (MJ hr))))
    (fun r hr ↦ hcy.trans (least r (TQ (JT (MJ hr)))))
    (fun r hr ↦ pure_of_no_label C h (JT (MJ hr)) (jnone r (MJ hr)) (fun hd ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨MJ hr,hd⟩)))
  have eqTJ : ∑ r ∈ J, f r + ∑ r ∈ A, f r = ∑ r ∈ T, f r := by
    exact Finset.sum_sdiff AT
  have eqJM : ∑ r ∈ M, f r + ∑ r ∈ B, f r = ∑ r ∈ J, f r := by
    exact Finset.sum_sdiff BJ
  have total : ∑ r ∈ T, f r ≤ (suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale := by
    change ∑ r ∈ A, f r ≤ _ at ar
    change ∑ r ∈ B, f r ≤ _ at br
    change ∑ r ∈ M, f r ≤ _ at mr
    change _ ≤ (((s.opens.map (fun c ↦ slotCap s.opens c base high)).sum + s.budget*tau +
        (high.map (markExcess s.opens tau)).sum + suffixMer cut : ℕ):ℚ)/suffixScale
    simp only [Nat.cast_add,add_div] at br ⊢
    linarith only [ar,br,mr,eqTJ,eqJM]
  have wk : (suffixUpper s.opens s.budget cap cut high:ℚ)/suffixScale < (margin:ℚ)/wt := by
    apply (div_lt_div_iff₀ (by exact_mod_cast suffixScale_pos) (by exact_mod_cast hwt)).2
    exact_mod_cast kill
  exact (not_lt_of_ge (hgap.trans ((target_deficit C h).trans total))) wk

theorem min_mem_pruneAtWith {keep : ℕ → Bool} (hkeep : PrimeFilter keep) {U X : Finset ℕ} {K H D y lo cap cut margin wt : ℕ}
    {s : SearchState} (C : Problem U K H D) (h : Represents U X s)
    (hy : y ∈ U \ X) (least : ∀ r ∈ U \ X, y ≤ r) (hlo : lo ≤ y) (hcap : y ≤ cap)
    (hwt : 0 < wt) (hgap : let L := (K:ℚ)/H * (((D-1:ℕ):ℚ)/D)
      (margin:ℚ)/wt ≤ (L-weight X)/L) :
    y ∈ pruneAt s.opens s.budget lo cap margin wt cut
      (candidatesWith keep s.opens s.budget lo cap) := by
  have inU := (Finset.mem_sdiff.mp hy).1
  have hy' := min_mem_candidatesWith (keep := keep) hkeep C.forest h.included hy least (tip_allowed C inU) hlo hcap
    (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 y inU) h.remaining (by rw [h.labels])
  let xs := candidatesWith keep s.opens s.budget lo cap
  have known (r : ℕ) (hr : r ∈ tips U X) (rl : lo ≤ r) (rc : r ≤ cap) : r ∈ xs := by
    obtain ⟨qr, no⟩ := Finset.mem_filter.mp hr
    have ru := (Finset.mem_sdiff.mp qr).1
    apply mem_candidatesWith_of_children (keep := keep) hkeep C.forest h.included qr (tip_allowed C ru) rl rc
      (fun c hc hc2 hc3 ↦ C.square c hc hc2 hc3 r ru) _ h.remaining (by rw [h.labels])
    intro c hc hc2 hc3 div
    by_contra outside
    have cm := C.forest.s1 c hc hc2 hc3 r ru div
    exact no c (Finset.mem_sdiff.mpr ⟨cm, outside⟩) div
  let high := xs.filter (fun z ↦ cut ≤ z)
  change y ∈ (if suffixUpper s.opens s.budget cap cut high * wt < margin * suffixScale then
    xs.filter (fun z ↦ z < cut) else xs)
  split
  next hk =>
    exact List.mem_filter.mpr ⟨hy', decide_eq_true (guaranteed_prune_lt_on C h hy least hlo hwt hgap known hk)⟩
  next => exact hy'

end PaletteGeneric

#print axioms PaletteGeneric.min_mem_pruneAtWith

namespace PaletteOnlyBridge

open Finset Erdos1052Fast Erdos1052Tail PaletteGeneric

theorem small_wheel_divides : PaletteClosed.smallWheel ∣ Nat.factorial 97 :=
  Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem keep_primes : PrimeFilter PaletteClosed.keep := by
  intro y hp allowed
  unfold PaletteClosed.keep
  split_ifs with hsmall hban hlittle
  · exact (allowed hban).elim
  · have trial : [2,3,5,7].any (fun c ↦ decide (1 < c ∧ c < y ∧ c ∣ y)) = false := by
      simp only [List.any_eq_false]
      intro c _ hh
      have hh := of_decide_eq_true hh
      rcases (Nat.dvd_prime hp).mp hh.2.2 with he | he <;> omega
    rw [trial]
    simp [hp.two_le]
  · have one : Nat.Coprime y PaletteClosed.smallWheel := hp.coprime_iff_not_dvd.mpr (fun h ↦
      hlittle (hp.dvd_factorial.mp (h.trans small_wheel_divides)))
    rw [show Nat.gcd y PaletteClosed.smallWheel = 1 from one]
    rfl
  · exact Erdos1052Palette.keep_large hp (by omega)

private theorem bounded_eq (O : List ℕ) (cap : ℕ) :
    PaletteClosed.boundedFamilies O cap = boundedFamilies O cap := by
  induction O generalizing cap with
  | nil => simp only [PaletteClosed.boundedFamilies, boundedFamilies]
  | cons c cs ih =>
    simp only [PaletteClosed.boundedFamilies, boundedFamilies, ih]

private theorem doubles_eq (keep : ℕ → Bool) (z f : ℕ) :
    PaletteClosed.doubleWindowWith keep z f = doubleWindowWith keep z f := by
  induction f generalizing z with
  | zero => rfl
  | succ f ih => simp only [PaletteClosed.doubleWindowWith, doubleWindowWith, ih]

private theorem family_eq (keep : ℕ → Bool) (w lo cap : ℕ) :
    PaletteClosed.familyWindowWith keep w lo cap = familyWindowWith keep w lo cap := by
  unfold PaletteClosed.familyWindowWith familyWindowWith
  exact doubles_eq _ _ _

theorem paletteCandidates_eq (O : List ℕ) (b lo cap : ℕ) :
    PaletteClosed.paletteCandidates O b lo cap = candidatesWith PaletteClosed.keep O b lo cap := by
  let lim := (cap + 1) / 2
  change (PaletteClosed.boundedFamilies O lim).flatMap _ = (boundedFamilies O lim).flatMap _
  rw [bounded_eq]
  apply List.flatMap_congr
  intro d _
  apply List.flatMap_congr
  intro j _
  change (if 3^j*d ≤ lim then PaletteClosed.familyWindowWith PaletteClosed.keep (3^j*d) lo cap else []) =
    (if 3^j*d ≤ lim then familyWindowWith PaletteClosed.keep (3^j*d) lo cap else [])
  by_cases hh : 3^j*d ≤ lim
  · simp only [hh, if_true]
    exact family_eq _ _ _ _
  · simp only [hh, if_false]

private theorem slots_eq (O : List ℕ) (c base : ℕ) (ys : List ℕ) :
    PaletteClosed.slotCap O c base ys = slotCap O c base ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have tagEq : PaletteClosed.tipTag O y = tipTag O y := rfl
    have costEq : PaletteClosed.tipCharge y = tipCharge y := rfl
    by_cases hc : tipTag O y == some c
    · simp only [PaletteClosed.slotCap, slotCap, ih, tagEq, costEq, hc, if_true]
    · simp only [PaletteClosed.slotCap, slotCap, ih, tagEq, costEq, hc]

private theorem merCost_eq (c e : ℕ) : PaletteClosed.merCost c e = merCost c e := by
  by_cases h : c ≤ 2^e-1
  · simp only [PaletteClosed.merCost, merCost, h, if_true]
    rfl
  · simp only [PaletteClosed.merCost, merCost, h, if_false]

private theorem suffixMer_eq (c : ℕ) : PaletteClosed.suffixMer c = suffixMer c := by
  have he : PaletteClosed.merCost c = merCost c := funext (merCost_eq c)
  simp only [PaletteClosed.suffixMer, suffixMer, he]
  rfl

private theorem suffixUpper_eq (O : List ℕ) (b cap cut : ℕ) (ys : List ℕ) :
    PaletteClosed.suffixUpper O b cap cut ys = suffixUpper O b cap cut ys := by
  simp only [PaletteClosed.suffixUpper, suffixUpper, slots_eq, suffixMer_eq]
  rfl

private theorem prune_eq (O : List ℕ) (b lo cap mg wt cut : ℕ) (ys : List ℕ) :
    PaletteClosed.pruneAt O b lo cap mg wt cut ys = pruneAt O b lo cap mg wt cut ys := by
  let high := ys.filter (fun y ↦ cut ≤ y)
  have scaleEq : PaletteClosed.suffixScale = suffixScale := rfl
  change (if PaletteClosed.suffixUpper O b cap cut high * wt < mg * PaletteClosed.suffixScale then _ else _) =
    (if suffixUpper O b cap cut high * wt < mg * suffixScale then _ else _)
  rw [suffixUpper_eq, scaleEq]

def view (s : PaletteClosed.SearchState) : SearchState :=
  ⟨s.opens, s.budget, s.num, s.den, s.lo⟩

theorem view_push (s : PaletteClosed.SearchState) (y : ℕ) :
    view (PaletteClosed.push s y) = Erdos1052Fast.push (view s) y := rfl

@[simp] theorem forceNat {α : Type} (n : ℕ) (f : ℕ → α) : PaletteClosed.withNat n f = f n := by
  cases n <;> rfl

@[simp] theorem forceNats {α : Type} (xs : List ℕ) (f : List ℕ → α) :
    PaletteClosed.withNats xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change PaletteClosed.withNat x (fun y ↦ PaletteClosed.withNats xs (fun ys ↦ f (y::ys))) = _
    rw [forceNat, ih]

@[simp] theorem forceState {α : Type} (s : PaletteClosed.SearchState)
    (f : PaletteClosed.SearchState → α) : PaletteClosed.withState s f = f s := by
  cases s; simp [PaletteClosed.withState]

theorem withLayer_eq (K H D : ℕ) (s : PaletteClosed.SearchState) (f : List ℕ → Bool) :
    PaletteClosed.withLayer K H D s f =
      if PaletteClosed.margin K H D s = 0 then false else f (PaletteClosed.children K H D s) := by
  by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
    simp only [PaletteClosed.withLayer, forceNat, forceNats, PaletteClosed.children,
      PaletteClosed.nextCap, PaletteClosed.nextLo, PaletteClosed.marginWeight,
      PaletteClosed.margin, PaletteClosed.gap, PaletteClosed.crossA, PaletteClosed.crossX, hm, if_true, if_false]

theorem replay_succ (K H D n : ℕ) (skip : PaletteClosed.SearchState → Bool)
    (s : PaletteClosed.SearchState) :
    PaletteClosed.replay K H D skip (n+1) s =
      if skip s then true else if PaletteClosed.margin K H D s = 0 then false else
        (PaletteClosed.children K H D s).all (fun y ↦ PaletteClosed.replay K H D skip n (PaletteClosed.push s y)) := by
  change PaletteClosed.withState s (fun t ↦ if skip t then true else PaletteClosed.withLayer K H D t
    (fun ys ↦ ys.all (fun y ↦ PaletteClosed.replay K H D skip n (PaletteClosed.push t y)))) = _
  rw [forceState, withLayer_eq]

def selectedCut (K H D : ℕ) (s : PaletteClosed.SearchState) : ℕ :=
  let lo := PaletteClosed.nextLo K H s
  let cap := PaletteClosed.nextCap K H D s
  let xs := PaletteClosed.paletteCandidates s.opens s.budget lo cap
  PaletteClosed.proposeCut s.opens s.budget lo cap
    (PaletteClosed.margin K H D s) (PaletteClosed.marginWeight K D s) xs

def semanticList (K H D cut : ℕ) (st : SearchState) : List ℕ :=
  let lo := nextLo K H st
  let cap := nextCap K H D st
  let xs := candidatesWith PaletteClosed.keep st.opens st.budget lo cap
  pruneAt st.opens st.budget lo cap (margin K H D st) (marginWeight K D st) cut xs

theorem same_children (K H D : ℕ) (s : PaletteClosed.SearchState) :
    PaletteClosed.children K H D s = semanticList K H D (selectedCut K H D s) (view s) := by
  let lo := PaletteClosed.nextLo K H s
  let cap := PaletteClosed.nextCap K H D s
  let mg := PaletteClosed.margin K H D s
  let wt := PaletteClosed.marginWeight K D s
  let cut := selectedCut K H D s
  let O := s.opens
  let b := s.budget
  let xs := PaletteClosed.paletteCandidates O b lo cap
  have hp := prune_eq O b lo cap mg wt cut xs
  have hx := congrArg (fun list ↦ pruneAt O b lo cap mg wt cut list) (paletteCandidates_eq O b lo cap)
  exact hp.trans hx

theorem semantic_min {U X : Finset ℕ} {K H D cut : ℕ} {st : SearchState}
    (C : Problem U K H D) (h : Represents U X st) (hm : 0 < margin K H D st) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∈ semanticList K H D cut st := by
  obtain ⟨y, hy, least, hlo, hcap, _⟩ := next_of_margin C h hm
  have hwt : 0 < marginWeight K D st :=
    Nat.mul_pos (Nat.mul_pos C.posK h.den_pos) (Nat.sub_pos_of_lt C.scale)
  let L : ℚ := (K : ℚ)/H * (((D-1 : ℕ) : ℚ)/D)
  have hL : 0 < L := by
    dsimp only [L]
    exact mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
      (div_pos (by exact_mod_cast Nat.sub_pos_of_lt C.scale)
        (by exact_mod_cast (Nat.zero_lt_one.trans C.scale)))
  have he : (1 - (margin K H D st:ℚ)/marginWeight K D st) * L = weight X := margin_scale C h hm
  have rat : (margin K H D st:ℚ)/marginWeight K D st ≤ (L-weight X)/L := by
    apply (le_div_iff₀ hL).mpr
    linarith only [he]
  refine ⟨y, hy, least, ?_⟩
  exact min_mem_pruneAtWith (keep := PaletteClosed.keep) keep_primes (cut := cut) C h hy least hlo hcap hwt rat

theorem step {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState}
    (C : Problem U K H D) (h : Represents U X (view s)) (hm : 0 < PaletteClosed.margin K H D s) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∈ PaletteClosed.children K H D s := by
  rw [same_children]
  exact semantic_min C h hm

/-- Каждая закрытая плитка даёт `Impossible`; переданные в `skip` плитки требуют своих доказательств. -/
theorem impossible_of_checked {U : Finset ℕ} {K H D : ℕ} (C : Problem U K H D)
    {skip : PaletteClosed.SearchState → Bool} (cert : ∀ s, skip s = true → Impossible U (view s)) :
    ∀ n s, PaletteClosed.replay K H D skip n s = true → Impossible U (view s) := by
  intro n
  induction n with
  | zero => exact fun s hs ↦ cert s hs
  | succ n ih =>
    intro s hs X hX
    by_cases known : skip s = true
    · exact cert s known X hX
    · have sk : skip s = false := Bool.eq_false_iff.mpr known
      rw [replay_succ] at hs
      simp only [sk, Bool.false_eq_true, if_false] at hs
      split at hs
      next => contradiction
      next nz =>
        obtain ⟨y, hy, hmin, hmem⟩ := step C hX (Nat.pos_of_ne_zero nz)
        have child := List.all_eq_true.mp hs y hmem
        apply ih (PaletteClosed.push s y) child (insert y X)
        rw [view_push]
        exact push_represents C.forest hX hy hmin

theorem k4_impossible {U : Finset ℕ} (C : Problem U 6561 4096 340282366920938463463374607431768211456)
    {n : ℕ} {s : PaletteClosed.SearchState} (checked : PaletteClosed.replay4 (fun _ ↦ false) n s = true) :
    Impossible U (view s) := impossible_of_checked C (fun _ hh ↦ by contradiction) n s checked

theorem impossible_of_closed {U : Finset ℕ} (C : Problem U 6561 4096 PaletteTiles.D)
    {s : PaletteClosed.SearchState} (done : PaletteTiles.Closed s) : Impossible U (view s) := by
  induction done with
  | node s nz _ ih =>
    intro X hs
    obtain ⟨y, hy, least, member⟩ := step C hs (Nat.pos_of_ne_zero nz)
    apply ih y member (insert y X)
    rw [view_push]
    exact push_represents C.forest hs hy least

end PaletteOnlyBridge

#print axioms PaletteOnlyBridge.paletteCandidates_eq
#print axioms PaletteOnlyBridge.step
#print axioms PaletteOnlyBridge.impossible_of_checked
#print axioms PaletteOnlyBridge.k4_impossible

#print axioms PaletteOnlyBridge.impossible_of_closed

namespace PaletteOnlyResult

open PaletteClosed PaletteOnlyBridge Erdos1052Fast

theorem small_impossible {U : Finset ℕ} (C : Problem U 6561 4096 PaletteTiles.D) :
    Impossible U (view ⟨[23,19],4,576,437,24⟩) := k4_impossible C subtree45

theorem medium_impossible {U : Finset ℕ} (C : Problem U 6561 4096 PaletteTiles.D) :
    Impossible U (view ⟨[23,11,5],3,1728,1265,24⟩) := k4_impossible C subtree246

theorem larger_impossible {U : Finset ℕ} (C : Problem U 6561 4096 PaletteTiles.D) :
    Impossible U (view BenchTree.s1) := impossible_of_closed C BenchTree.done1

theorem no_window4_if_root_closed (hc : PaletteTiles.Closed (PaletteClosed.start 6)) :
    ∀ U, ¬ Erdos1052Window.Window 4 U := by
  intro U hu
  obtain ⟨C, budget⟩ := problem_of_window hu
  have hStart := start_represents C budget
  exact impossible_of_closed C hc ∅ hStart

end PaletteOnlyResult

#print axioms PaletteOnlyResult.small_impossible
#print axioms PaletteOnlyResult.medium_impossible
#print axioms PaletteOnlyResult.larger_impossible
#print axioms PaletteOnlyResult.no_window4_if_root_closed
