import Checkpoint
import FastCandidates
import ForestTips
import KernelSort

/-! Целые верхние оценки для проверяемого отсечения суффикса. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail Erdos1052Frontier

def suffixScale : ℕ := 2^120

def tipCharge (y : ℕ) : ℕ := (2*suffixScale+y)/(y+1)

def tipTag (O : List ℕ) (y : ℕ) : Option ℕ := O.find? (fun c ↦ (y+1)%c == 0)

def chargedMark (O : List ℕ) (y : ℕ) : Bool :=
  (tipTag O y).isNone && (y+1)%3 == 0

def slotCap (O : List ℕ) (c base : ℕ) : List ℕ → ℕ
  | [] => base
  | y :: ys => if tipTag O y == some c then max (tipCharge y) (slotCap O c base ys)
               else slotCap O c base ys

def markExcess (O : List ℕ) (tau y : ℕ) : ℕ :=
  if chargedMark O y then tipCharge y - tau else 0

def markThreshold (O : List ℕ) (b base : ℕ) (high : List ℕ) : ℕ :=
  let vals := sortNums true ((high.filter (chargedMark O)).map tipCharge)
  max base (vals[b-1]?.getD base)

def merExps : List ℕ := [5,7,13,17,19,31,61,89,107]

def merCost (cut e : ℕ) : ℕ :=
  if cut ≤ 2^e-1 then tipCharge (2^e-1) else 0

def suffixMer (cut : ℕ) : ℕ := 1 + (merExps.map (merCost cut)).sum

def suffixUpper (O : List ℕ) (b cap cut : ℕ) (high : List ℕ) : ℕ :=
  let base := tipCharge (cap+1)
  let tau := markThreshold O b base high
  (O.map (fun c ↦ slotCap O c base high)).sum + b*tau +
    (high.map (markExcess O tau)).sum + suffixMer cut

def pruneAt (O : List ℕ) (b _lo cap margin wt cut : ℕ) (xs : List ℕ) : List ℕ :=
  let high := xs.filter (fun y ↦ cut ≤ y)
  if suffixUpper O b cap cut high * wt < margin * suffixScale then
    xs.filter (fun y ↦ y < cut)
  else xs

theorem suffixScale_pos : 0 < suffixScale := by decide

theorem charge_le (y : ℕ) : (2 : ℚ)/((y : ℚ)+1) ≤ (tipCharge y : ℚ)/suffixScale :=
  rounded_terminal_charge y suffixScale suffixScale_pos

theorem far_charge_le {cap r : ℕ} (h : cap < r) :
    (2 : ℚ)/((r : ℚ)+1) ≤ (tipCharge (cap+1) : ℚ)/suffixScale := by
  calc
    (2:ℚ)/((r:ℚ)+1) ≤ (2:ℚ)/(((cap+1:ℕ):ℚ)+1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (show cap+1+1 ≤ r+1 by omega)
    _ ≤ _ := charge_le _

theorem base_le_slot (O : List ℕ) (c base : ℕ) (ys : List ℕ) :
    base ≤ slotCap O c base ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [slotCap]
    split
    · exact ih.trans (le_max_right _ _)
    · exact ih

theorem charge_le_slot {O ys : List ℕ} {y c base : ℕ} (hy : y ∈ ys)
    (ht : tipTag O y = some c) : tipCharge y ≤ slotCap O c base ys := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [slotCap,ht]
    · simp only [slotCap]
      split
      · exact (ih hy).trans (le_max_right _ _)
      · exact ih hy

theorem list_sum_dominates (ys : List ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ ys.toFinset, f y ≤ (ys.map f).sum := by
  classical
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : y ∈ ys.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h]
      omega

theorem scaled_list_major {M : Finset ℕ} {ys : List ℕ} {g : ℕ → ℚ} {f : ℕ → ℕ}
    (hm : M ⊆ ys.toFinset)
    (hv : ∀ y ∈ M, g y ≤ (f y : ℚ)/suffixScale) :
    ∑ y ∈ M, g y ≤ ((ys.map f).sum : ℚ)/suffixScale := by
  calc
    ∑ y ∈ M, g y ≤ ∑ y ∈ M, (f y : ℚ)/suffixScale := Finset.sum_le_sum hv
    _ = ((∑ y ∈ M,f y : ℕ):ℚ)/suffixScale := by rw [← Finset.sum_div]; push_cast; rfl
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.sum_le_sum_of_subset hm).trans (list_sum_dominates ys f)

/-- All primes of the form 2^e-1 with e<124 and the problem's exclusions
are covered by the nine listed exponents. Only excluded values are tested. -/
theorem mer_checks : (List.range 124).all (fun e ↦
    decide (e ∈ merExps) || !(decide (Nat.Prime e)) || !keepCandidate (2^e-1)) = true := by
  decide +kernel

theorem mer_small_mem {e y : ℕ} (he : e < 124) (hp : y.Prime)
    (ok : y ∉ forbidden) (eq : y+1=2^e) : e ∈ merExps := by
  have eq' : y = 2^e-1 := by omega
  have h1 : e ≠ 1 := by
    rintro rfl
    norm_num at eq
    have := hp.two_le
    omega
  have hep := (Nat.prime_of_pow_sub_one_prime h1 (eq' ▸ hp)).2
  have h := List.all_eq_true.mp mer_checks e (List.mem_range.mpr he)
  have keep := keepCandidate_of_prime hp ok
  rw [eq'] at keep
  by_contra hn
  simp [hn,hep,keep] at h

end Erdos1052Fast
