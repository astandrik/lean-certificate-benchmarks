import Checkpoint
import FastCandidates
import Cutoff

/-! Натуральные границы следующей вершины и их связь с рациональной оценкой хвоста. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail

def crossA (K : ℕ) (s : SearchState) : ℕ := K * s.den
def crossX (H : ℕ) (s : SearchState) : ℕ := H * s.num
def gap (K H : ℕ) (s : SearchState) : ℕ := crossA K s - crossX H s
def margin (K H D : ℕ) (s : SearchState) : ℕ := gap K H s * D - crossA K s
def marginWeight (K D : ℕ) (s : SearchState) : ℕ := crossA K s * (D - 1)
def nextLo (K H : ℕ) (s : SearchState) : ℕ := max s.lo (crossX H s / gap K H s + 1)
def nextCap (K H D : ℕ) (s : SearchState) : ℕ :=
  (2 * (s.opens.length + s.budget) + 4) * marginWeight K D s / margin K H D s

theorem crossX_lt_crossA {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) : crossX H s < crossA K s := by
  have hweight := (weight_mono C.forest h.included (Finset.Subset.refl U)).trans_lt C.upper
  rw [h.ratio] at hweight
  have hc := (div_lt_div_iff₀ (show (0 : ℚ) < s.den by exact_mod_cast h.den_pos)
    (show (0 : ℚ) < H by exact_mod_cast C.posH)).mp hweight
  have hn : s.num * H < K * s.den := by exact_mod_cast hc
  simpa only [crossX, crossA, Nat.mul_comm H s.num] using hn

/-- Любой новый множитель всё ещё должен помещаться под строгой верхней границей цели. -/
theorem member_ge_nextLo {U X : Finset ℕ} {K H D y : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) (hy : y ∈ U \ X) : nextLo K H s ≤ y := by
  obtain ⟨hyU, hyX⟩ := Finset.mem_sdiff.mp hy
  have hyp := (C.forest.hP y hyU).1.pos
  have hyq : (0 : ℚ) < y := by exact_mod_cast hyp
  have hden : (0 : ℚ) < s.den := by exact_mod_cast h.den_pos
  have hH : (0 : ℚ) < H := by exact_mod_cast C.posH
  have hmono := (weight_mono C.forest (Finset.insert_subset hyU h.included)
    (Finset.Subset.refl U)).trans_lt C.upper
  have hins : weight (insert y X) = ((y : ℚ) + 1) / y * weight X := Finset.prod_insert hyX
  rw [hins, h.ratio, div_mul_div_comm] at hmono
  have hc := (div_lt_div_iff₀ (mul_pos hyq hden) hH).mp hmono
  have hnat : (y + 1) * s.num * H < K * (y * s.den) := by exact_mod_cast hc
  have hxa := crossX_lt_crossA C h
  have hdiff : gap K H s + crossX H s = crossA K s := Nat.sub_add_cancel hxa.le
  have hsum : y * gap K H s + y * crossX H s = y * crossA K s := by rw [← Nat.mul_add, hdiff]
  have hlt : crossX H s < y * gap K H s := by
    unfold crossX crossA at hsum
    unfold crossX
    nlinarith only [hsum, hnat]
  apply max_le (h.after y hy)
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hxa)).mpr hlt)

private theorem margin_ratio {a x D : ℕ} (hxa : x ≤ a) (ha : 0 < a) (hD : 1 < D)
    (hm : a < (a - x) * D) :
    1 - ((((a - x) * D - a : ℕ) : ℚ) / ((a * (D - 1) : ℕ) : ℚ)) =
      (x : ℚ) * D / ((a : ℚ) * ((D : ℚ) - 1)) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hdq : (1 : ℚ) < D := by exact_mod_cast hD
  have hd0 : (D : ℚ) - 1 ≠ 0 := by linarith
  simp only [Nat.cast_sub hm.le, Nat.cast_mul, Nat.cast_sub hxa, Nat.cast_sub hD.le, Nat.cast_one]
  field_simp
  ring

theorem margin_scale {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) (hm : 0 < margin K H D s) :
    (1 - (margin K H D s : ℚ) / marginWeight K D s) *
      ((K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)) = weight X := by
  have hcmp := crossX_lt_crossA C h
  have he := margin_ratio hcmp.le (Nat.mul_pos C.posK h.den_pos) C.scale
    (Nat.sub_pos_iff_lt.mp hm)
  rw [show 1 - (margin K H D s : ℚ) / marginWeight K D s = _ from he, h.ratio]
  simp only [crossX, crossA, Nat.cast_mul, Nat.cast_sub C.scale.le, Nat.cast_one]
  have hH : (H : ℚ) ≠ 0 := by exact_mod_cast C.posH.ne'
  have hK : (K : ℚ) ≠ 0 := by exact_mod_cast C.posK.ne'
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast h.den_pos.ne'
  have hDq : (1 : ℚ) < D := by exact_mod_cast C.scale
  have hD : (D : ℚ) ≠ 0 := by linarith
  have hD1 : (D : ℚ) - 1 ≠ 0 := by linarith
  field_simp

theorem next_of_margin {U X : Finset ℕ} {K H D : ℕ} {s : SearchState}
    (C : Problem U K H D) (h : Represents U X s) (hm : 0 < margin K H D s) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ nextLo K H s ≤ y ∧ y ≤ nextCap K H D s ∧
      y ∈ fastCandidates s.opens s.budget (nextLo K H s) (nextCap K H D s) := by
  let L : ℚ := (K : ℚ) / H * (((D - 1 : ℕ) : ℚ) / D)
  have hw : 0 < marginWeight K D s := Nat.mul_pos (Nat.mul_pos C.posK h.den_pos) (Nat.sub_pos_of_lt C.scale)
  have hmq : (0 : ℚ) < margin K H D s := by exact_mod_cast hm
  have hwq : (0 : ℚ) < marginWeight K D s := by exact_mod_cast hw
  have hDp : 0 < D - 1 := Nat.sub_pos_of_lt C.scale
  have hL : 0 < L := by
    unfold L
    exact mul_pos (div_pos (by exact_mod_cast C.posK) (by exact_mod_cast C.posH))
      (div_pos (by exact_mod_cast hDp) (by exact_mod_cast (Nat.zero_lt_one.trans C.scale)))
  have hx := margin_scale C h hm
  change (1 - (margin K H D s : ℚ) / marginWeight K D s) * L = weight X at hx
  have hlt : weight X < L := by
    rw [← hx]
    nlinarith only [mul_pos (div_pos hmq hwq) hL]
  have hne : (U \ X).Nonempty := by
    by_contra hn
    have hu : U ⊆ X := by
      intro r hr
      by_contra houtside
      exact hn ⟨r, Finset.mem_sdiff.mpr ⟨hr, houtside⟩⟩
    have hux := Finset.Subset.antisymm hu h.included
    have hl : L ≤ weight U := C.lower
    rw [hux] at hl
    exact (not_lt_of_ge hl) hlt
  let y := (U \ X).min' hne
  have hy : y ∈ U \ X := Finset.min'_mem _ hne
  have hmin : ∀ r ∈ U \ X, y ≤ r := fun r hr ↦ Finset.min'_le _ r hr
  have hyU := (Finset.mem_sdiff.mp hy).1
  obtain ⟨hgt, hAllowed⟩ := C.allow y hyU
  have hp := (C.forest.hP y hyU).1
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hy5 : 5 ≤ y := by omega
  have hOK : y ∉ forbidden := by
    simpa [forbidden, Nat.ne_of_gt hgt] using hAllowed
  let e := s.opens.length + s.budget
  let B := ((y : ℚ) + 1) / (y - 1)
  let Z := ((y : ℚ) + 1) / (y - 3)
  have hy5q : (5 : ℚ) ≤ y := by exact_mod_cast hy5
  have hB : 1 ≤ B := (le_div_iff₀ (show (0 : ℚ) < y - 1 by linarith)).mpr (by linarith)
  have hZ : 0 ≤ Z := div_nonneg (by positivity) (by linarith)
  have hcount : (openMembers X).card + s.budget ≤ e := by
    rw [← h.labels]
    exact Nat.add_le_add_right (List.toFinset_card_le _) _
  have htail := tail_weight_le C.forest h.included hy5 hmin h.remaining
  have hprod : (∏ q ∈ U \ X, (1 + 1 / (q : ℚ))) ≤ B ^ e * Z :=
    htail.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hcount) hZ)
  have hsplit : weight X * (∏ q ∈ U \ X, (1 + 1 / (q : ℚ))) = weight U := by
    have he : (∏ q ∈ U \ X, (1 + 1 / (q : ℚ))) = weight (U \ X) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hpos : (0 : ℚ) < q := by exact_mod_cast (C.forest.hP q (Finset.mem_sdiff.mp hq).1).1.pos
      field_simp
    rw [he, mul_comm]
    exact Finset.prod_sdiff h.included
  have hlower : L ≤ weight X * (B ^ e * Z) := C.lower.trans
    (hsplit ▸ mul_le_mul_of_nonneg_left hprod (weight_pos C.forest h.included).le)
  have hpossible : 1 ≤ (1 - (margin K H D s : ℚ) / marginWeight K D s) * (B ^ e * Z) := by
    by_contra! hsmall
    have hlt' := mul_lt_mul_of_pos_right hsmall hL
    rw [one_mul] at hlt'
    have hadd : (1 - (margin K H D s : ℚ) / marginWeight K D s) * (B ^ e * Z) * L =
        weight X * (B ^ e * Z) := by rw [← hx]; ring
    rw [hadd] at hlt'
    exact (not_lt_of_ge hlower) hlt'
  have hcap' : y + 1 ≤ nextCap K H D s := next_ceiling_of_possible hy5 hm hw hpossible
  have hcap : y ≤ nextCap K H D s := (Nat.le_succ y).trans hcap'
  have hlo := member_ge_nextLo C h hy
  exact ⟨y, hy, hmin, hlo, hcap, min_mem_fastCandidates C.forest h.included hy hmin hOK hlo hcap
    (fun c hc h2 h3 ↦ C.square c hc h2 h3 y hyU) h.remaining (by rw [h.labels])⟩

end Erdos1052Fast

#print axioms Erdos1052Fast.crossX_lt_crossA
#print axioms Erdos1052Fast.member_ge_nextLo
#print axioms Erdos1052Fast.next_of_margin
