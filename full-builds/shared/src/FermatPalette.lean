import PaletteNumeric

/-! Таблица составных чисел с быстрым поиском по метке. -/
namespace FermatPalette

/-- Числовая часть `ResidualFrontier.powModF`, открытого сертификата PR 66948. -/
def powMod (v f b e : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat → Nat) (fun _ ↦ Nat.mod 1 v)
    (fun _ ih k ↦ Nat.mod (Nat.mul (Nat.pow (ih (Nat.div k 256)) 256)
      (Nat.pow b (Nat.mod k 256))) v) f e

def certificate (v : Nat) : Bool := decide (3<v ∧ v<2^128 ∧ powMod v 16 3 (v-1)≠1)

inductive Tree where
  | empty
  | node (label : Nat) (before after : Tree)

def contains : Tree → Nat → Bool
  | .empty, _ => false
  | .node k l r, y =>
    if y=k then true else if y<k then contains l y else contains r y

def good : Tree → Bool
  | .empty => true
  | .node k l r => certificate k && (good l && good r)

inductive Verified : Tree → Prop where
  | empty : Verified .empty
  | node {k : Nat} {l r : Tree} (cert : certificate k = true)
      (left : Verified l) (right : Verified r) : Verified (.node k l r)

theorem verified {t : Tree} (check : good t = true) : Verified t := by
  induction t with
  | empty => exact .empty
  | node k l r li ri =>
    simp only [good,Bool.and_eq_true] at check
    exact .node check.1 (li check.2.1) (ri check.2.2)

def keep (t : Tree) (y : Nat) : Bool := PaletteClosed.keep y && !contains t y

end FermatPalette

#print axioms FermatPalette.verified
