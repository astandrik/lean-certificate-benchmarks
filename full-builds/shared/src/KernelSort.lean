import Init

/-! Сортировка коротких списков с прозрачными для ядра определениями. -/

namespace Erdos1052Fast

def insertNum (descending : Bool) (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x::xs => if (if descending then Nat.ble x n else Nat.ble n x)
    then n::x::xs else x::insertNum descending n xs

def sortNums (descending : Bool) : List Nat → List Nat
  | [] => []
  | x::xs => insertNum descending x (sortNums descending xs)

end Erdos1052Fast
