import EarlyGapNumbers

/-! Достаточный множитель и округлённая цена первого ребра. -/
namespace FilteredFirstEdge

def firstIndex (allow : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let i := firstIndex allow n
    if i = n + 1 ∧ allow i = false then i + 1 else i

def factor (keep : Nat → Bool) (fuel q : Nat) : Nat :=
  2 * firstIndex (fun i ↦ keep (2 * i * q - 1)) fuel

def price (keep : Nat → Bool) (fuel q : Nat) : Nat :=
  let a := factor keep fuel q
  let den := a * (q + 1)
  ((a + 2) * PaletteClosed.suffixScale + (den - 1)) / den

end FilteredFirstEdge
