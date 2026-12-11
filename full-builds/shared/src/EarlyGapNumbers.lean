import PaletteNumeric

/-! Целая стоимость явного начала пути с нижней границей первого множителя. -/
namespace EarlyGapNumbers

open PaletteClosed (SearchState)
open Erdos1052Fast (sortNums)

def smallDivisors : List Nat := [3, 5, 7, 11, 13]

def badDouble (t : Nat) : Bool :=
  smallDivisors.any (fun d => decide (1 < d ∧ d < 2*t-1 ∧ d ∣ 2*t-1))

def factor (t : Nat) : Nat := if badDouble t then 4 else 2

theorem factor_eq_cases (t : Nat) : factor t = 2 ∨ factor t = 4 := by
  unfold factor
  split <;> simp

theorem badDouble_iff (t : Nat) :
    badDouble t = true ↔ ∃ d ∈ smallDivisors, 1 < d ∧ d < 2*t-1 ∧ d ∣ 2*t-1 := by
  simp only [badDouble, List.any_eq_true, decide_eq_true_eq]

theorem factor_four_divisor {t : Nat} (h : factor t = 4) :
    ∃ d, 1 < d ∧ d < 2*t-1 ∧ d ∣ 2*t-1 := by
  have bad : badDouble t = true := by
    cases hm : badDouble t <;> simp [factor, hm] at *
  obtain ⟨d, _, proper⟩ := (badDouble_iff t).mp bad
  exact ⟨d, proper⟩

def price (t : Nat) : Nat :=
  let a := factor t
  let den := a*(t+1)
  ((a+2)*PaletteClosed.suffixScale + (den-1))/den

def slotCap (O : List Nat) (c base : Nat) : List Nat → Nat
  | [] => base
  | y :: ys =>
    if PaletteClosed.tipTag O y == some c then max (price y) (slotCap O c base ys)
    else slotCap O c base ys

def markExcess (O : List Nat) (tau y : Nat) : Nat :=
  if PaletteClosed.chargedMark O y then price y - tau else 0

def markThreshold (O : List Nat) (b base : Nat) (high : List Nat) : Nat :=
  let vals := sortNums true ((high.filter (PaletteClosed.chargedMark O)).map price)
  max base (vals[b-1]?.getD base)

def suffixUpper (O : List Nat) (b cap cut : Nat) (high : List Nat) : Nat :=
  let base := PaletteClosed.tipCharge (cap+1)
  let tau := markThreshold O b base high
  (O.map (fun c => slotCap O c base high)).sum + b*tau +
    (high.map (markExcess O tau)).sum + PaletteClosed.suffixMer cut

def pruneAt (O : List Nat) (b _lo cap margin wt cut : Nat) (xs : List Nat) : List Nat :=
  let high := xs.filter (fun y => cut ≤ y)
  if suffixUpper O b cap cut high * wt < margin * PaletteClosed.suffixScale then
    xs.filter (fun y => y < cut)
  else xs

/-- Без открытой метки и без расхода троек начало относится к классу Мерсенна. -/
def scanProposal (O : List Nat) (lo mg wt : Nat) :
    List Nat → List (Nat × Nat) → List Nat → Nat → Nat
  | [], _, _, _ => lo
  | y :: ys, slots, marked, total =>
    let (delta, slots', marked') := match PaletteClosed.tipTag O y with
      | some c =>
        let (d, next) := PaletteClosed.bumpOpen c (price y) slots
        (d, next, marked)
      | none =>
        if (y+1)%3 == 0 then
          let (d, next) := PaletteClosed.bumpMarked (price y) marked
          (d, slots, next)
        else (PaletteClosed.roundedCharge y, slots, marked)
    let ub := total+delta
    if mg*PaletteClosed.precisionUnit ≤ ub*wt then y+1
    else scanProposal O lo mg wt ys slots' marked' ub

def proposeCut (O : List Nat) (b lo cap mg wt : Nat) (xs : List Nat) : Nat :=
  let base := PaletteClosed.roundedCharge (cap+1)
  let slots := O.map (fun c => (c,base))
  let marked := List.replicate b base
  let total := (O.length+b)*base + PaletteClosed.mersenneAllowance cap
  scanProposal O lo mg wt (sortNums true xs) slots marked total

def childrenWith (keep : Nat → Bool) (K H D : Nat) (s : SearchState) : List Nat :=
  let lo := PaletteClosed.nextLo K H s
  let cap := PaletteClosed.nextCap K H D s
  let mg := PaletteClosed.margin K H D s
  let wt := PaletteClosed.marginWeight K D s
  let xs := PaletteClosed.candidatesWith keep s.opens s.budget lo cap
  let cut := proposeCut s.opens s.budget lo cap mg wt xs
  pruneAt s.opens s.budget lo cap mg wt cut xs

def children (K H D : Nat) (s : SearchState) : List Nat := childrenWith PaletteClosed.keep K H D s

end EarlyGapNumbers

#print axioms EarlyGapNumbers.factor_eq_cases
#print axioms EarlyGapNumbers.badDouble_iff
#print axioms EarlyGapNumbers.factor_four_divisor
