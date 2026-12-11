import FilteredGapNumbers

/-! Поиск нижней границы простых в заданной прогрессии за пределом окна. -/
namespace TipProgression

def properDivisor (factors : List Nat) (q : Nat) : Bool :=
  factors.any fun d ↦ decide (1 < d ∧ d < q ∧ d ∣ q)

def advance (factors : List Nat) (stride : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if properDivisor factors (stride * i - 1) then advance factors stride fuel (i + 1) else i

def lower (factors : List Nat) (fuel cap stride : Nat) : Nat :=
  stride * advance factors stride fuel ((cap + 1) / stride + 1) - 1

def price (factors : List Nat) (fuel cap stride : Nat) : Nat :=
  PaletteClosed.tipCharge (lower factors fuel cap stride)

def smallFactors : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

end TipProgression
