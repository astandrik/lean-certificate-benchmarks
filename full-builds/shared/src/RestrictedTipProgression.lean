import TipProgression

/-! Нижняя граница прогрессии после исключения недопустимых чисел. -/
namespace RestrictedTipProgression

def advance (reject : Nat → Bool) (stride : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if reject (stride * i - 1) then advance reject stride fuel (i + 1) else i

def lower (reject : Nat → Bool) (fuel cap stride : Nat) : Nat :=
  stride * advance reject stride fuel ((cap + 1) / stride + 1) - 1

def budgetZero (factors : List Nat) (q : Nat) : Bool :=
  ((q + 1) % 3 == 0) || TipProgression.properDivisor factors q

end RestrictedTipProgression
