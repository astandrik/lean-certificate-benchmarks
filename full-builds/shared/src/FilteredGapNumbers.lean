import FilteredFirstEdgeCore

/-! Кандидаты после отсечения по цене первого допустимого чётного множителя. -/
namespace FilteredGapNumbers

open PaletteClosed
open Erdos1052Fast (sortNums)

def slotCap (openLabels : List Nat) (label base : Nat) : List (Nat × Nat) → Nat
  | [] => base
  | (q, cost) :: tail =>
    if tipTag openLabels q == some label then max cost (slotCap openLabels label base tail)
    else slotCap openLabels label base tail

def markExcess (openLabels : List Nat) (threshold : Nat) (row : Nat × Nat) : Nat :=
  if chargedMark openLabels row.1 then row.2 - threshold else 0

def markThreshold (openLabels : List Nat) (budget base : Nat) (rows : List (Nat × Nat)) : Nat :=
  let costs := sortNums true ((rows.filter (fun row ↦ chargedMark openLabels row.1)).map Prod.snd)
  max base (costs[budget - 1]?.getD base)

def suffixUpper (price : Nat → Nat) (openLabels : List Nat) (budget cap cut : Nat)
    (high : List Nat) : Nat :=
  let base := tipCharge (cap + 1)
  let rows := high.map (fun q ↦ (q, price q))
  let threshold := markThreshold openLabels budget base rows
  (openLabels.map (fun label ↦ slotCap openLabels label base rows)).sum + budget * threshold +
    (rows.map (markExcess openLabels threshold)).sum + suffixMer cut

def pruneAt (price : Nat → Nat) (openLabels : List Nat) (budget cap margin wt cut : Nat)
    (candidates : List Nat) : List Nat :=
  let high := candidates.filter (fun q ↦ cut ≤ q)
  if suffixUpper price openLabels budget cap cut high * wt < margin * suffixScale then
    candidates.filter (fun q ↦ q < cut)
  else candidates

private def scanProposal (openLabels : List Nat) (lo margin wt : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → List Nat → Nat → Nat
  | [], _, _, _ => lo
  | (q, cost) :: tail, slots, marked, total =>
    let (delta, nextSlots, nextMarked) := match tipTag openLabels q with
      | some label =>
        let (delta, next) := bumpOpen label cost slots
        (delta, next, marked)
      | none =>
        if (q + 1) % 3 == 0 then
          let (delta, next) := bumpMarked cost marked
          (delta, slots, next)
        else (roundedCharge q, slots, marked)
    let upper := total + delta
    if margin * precisionUnit ≤ upper * wt then q + 1
    else scanProposal openLabels lo margin wt tail nextSlots nextMarked upper

def proposeCut (price : Nat → Nat) (openLabels : List Nat) (budget lo cap margin wt : Nat)
    (candidates : List Nat) : Nat :=
  let base := roundedCharge (cap + 1)
  let slots := openLabels.map (fun label ↦ (label, base))
  let marked := List.replicate budget base
  let total := (openLabels.length + budget) * base + mersenneAllowance cap
  let rows := (sortNums true candidates).map (fun q ↦ (q, price q))
  scanProposal openLabels lo margin wt rows slots marked total

def childrenWith (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) : List Nat :=
  let lo := nextLo K H s
  let cap := nextCap K H D s
  let margin := PaletteClosed.margin K H D s
  let wt := marginWeight K D s
  let candidates := candidatesWith candidateKeep s.opens s.budget lo cap
  let price := FilteredFirstEdge.price parentKeep fuel
  let cut := proposeCut price s.opens s.budget lo cap margin wt candidates
  pruneAt price s.opens s.budget cap margin wt cut candidates

end FilteredGapNumbers
