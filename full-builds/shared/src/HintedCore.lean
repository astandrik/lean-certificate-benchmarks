import PaletteTiles

/-! Проверяющий конечное дерево при подсказанных отсечениях. Первый код 0 с индексом
    обращается к ранее доказанной границе, остальные коды предлагают значение cut. -/

namespace HintedCore

open PaletteClosed

abbrev D := PaletteTiles.D

/-- Номера предложений являются данными. Любой номер задаёт корректную попытку отсечения. -/
def cutFor (lo cap hint : Nat) : Nat :=
  match hint with
  | 0 => lo
  | 1 => cap+1
  | n+2 => n

def candidatesAt (keep : Nat → Bool) (s : SearchState) (lo cap mg wt hint : Nat) : List Nat :=
  if cap<lo then [] else
    let xs := candidatesWith keep s.opens s.budget lo cap
    withNats xs (fun ys ↦ match ys with
      | [] => []
      | z::zs => withNat (cutFor lo cap hint) (fun cut ↦
        pruneAt s.opens s.budget lo cap mg wt cut (z::zs)))

def children (keep : Nat → Bool) (s : SearchState) (hint : Nat) : List Nat :=
  candidatesAt keep s (nextLo 6561 4096 s) (nextCap 6561 4096 D s)
    (margin 6561 4096 D s) (marginWeight 6561 D s) hint

def walk (run : Nat → List Nat → Option (List Nat)) : List Nat → List Nat → Option (List Nat)
  | [], data => some data
  | y :: ys, data => (run y data).bind (walk run ys)

def layer (keep : Nat → Bool) (s : SearchState) (hint : Nat)
    (cont : List Nat → Option (List Nat)) : Option (List Nat) :=
  withNat (6561*s.den) fun a ↦ withNat (4096*s.num) fun x ↦
  withNat (a-x) fun diff ↦ withNat (diff*D-a) fun mg ↦
  if mg=0 then none else
  withNat (a*(D-1)) fun wt ↦ withNat (max s.lo (x/diff+1)) fun lo ↦
  withNat ((2*(s.opens.length+s.budget)+4)*wt/mg) fun cap ↦
  withNats (candidatesAt keep s lo cap mg wt hint) cont

def boundary (known : List SearchState) (s : SearchState) : List Nat → Option (List Nat)
  | [] => none
  | i::rest => if known[i]? = some s then some rest else none

def replay (keep : Nat → Bool) (known : List SearchState) :
    Nat → SearchState → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, s, 0 :: rest => boundary known s rest
  | n+1, s, (h+1) :: rest => withState s (fun st ↦
      layer keep st h (fun ys ↦ walk (fun y ↦ replay keep known n (push st y)) ys rest))
  | _+1, _, [] => none

def accepts (keep : Nat → Bool) (known : List SearchState) (fuel : Nat)
    (s : SearchState) (data : List Nat) : Bool := replay keep known fuel s data == some []

/-- Чистое дерево сертификатов, отдельно от семантики в Mathlib. -/
inductive Done (keep : Nat → Bool) : SearchState → Prop where
  | node (s : SearchState) (hint : Nat) (margin_pos : margin 6561 4096 D s ≠ 0)
      (steps : ∀ y ∈ children keep s hint, Done keep (push s y)) : Done keep s

abbrev AllDone (keep : Nat → Bool) (known : List SearchState) := ∀ s ∈ known, Done keep s

theorem noneDone (keep : Nat → Bool) : AllDone keep [] := by intro s h; cases h

theorem consDone {keep : Nat → Bool} {s : SearchState} {xs : List SearchState}
    (h : Done keep s) (hs : AllDone keep xs) : AllDone keep (s :: xs) := by
  intro t ht
  exact (List.mem_cons.mp ht).elim (fun he ↦ he ▸ h) (hs t)

theorem nat_value {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by cases n <;> rfl

theorem list_value {α : Type} (xs : List Nat) (f : List Nat → α) : withNats xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change withNat x (fun y ↦ withNats xs (fun ys ↦ f (y::ys))) = _
    rw [nat_value,ih]

theorem state_value {α : Type} (s : SearchState) (f : SearchState → α) : withState s f = f s := by
  cases s; simp [withState,nat_value,list_value]

private theorem layer_eq (keep : Nat → Bool) (s : SearchState) (hint : Nat)
    (cont : List Nat → Option (List Nat)) : layer keep s hint cont =
      if margin 6561 4096 D s = 0 then none else cont (children keep s hint) := by
  by_cases hm : (6561*s.den - 4096*s.num)*D - 6561*s.den = 0 <;>
    simp only [layer,nat_value,list_value,children,nextLo,nextCap,margin,marginWeight,gap,crossA,crossX,
      hm,if_true,if_false]

private theorem walk_ok {run : Nat → List Nat → Option (List Nat)}
    {xs data rest : List Nat} (ok : walk run xs data = some rest) :
    ∀ y ∈ xs, ∃ b e, run y b = some e := by
  induction xs generalizing data with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    cases hx : run x data with
    | none => simp [walk,hx] at ok
    | some tail =>
      have hw : walk run xs tail = some rest := by simpa [walk,hx] using ok
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨data,tail,hx⟩
      · exact ih hw y hy

private theorem boundary_mem {known : List SearchState} {s : SearchState} {data rest : List Nat}
    (ok : boundary known s data = some rest) : s ∈ known := by
  cases data with
  | nil => cases ok
  | cons i tail =>
    simp only [boundary] at ok
    split at ok
    next he => exact List.mem_of_getElem? he
    next => cases ok

theorem close_after {keep : Nat → Bool} {known : List SearchState} (previous : AllDone keep known)
    (fuel : Nat) {s : SearchState} {data rest : List Nat}
    (ok : replay keep known fuel s data = some rest) : Done keep s := by
  induction fuel generalizing s data rest with
  | zero => cases ok
  | succ n ih =>
    cases data with
    | nil => cases ok
    | cons tag tail =>
      cases tag with
      | zero => exact previous s (boundary_mem ok)
      | succ hint =>
        simp only [replay,state_value,layer_eq] at ok
        split at ok
        next => cases ok
        next hm =>
          apply Done.node s hint hm
          intro y hy
          obtain ⟨b,e,m⟩ := walk_ok ok y hy
          exact ih m

theorem close {keep : Nat → Bool} {known : List SearchState} (previous : AllDone keep known)
    (fuel : Nat) (s : SearchState) (data : List Nat) (ok : accepts keep known fuel s data = true) :
    Done keep s := close_after previous fuel (beq_iff_eq.mp ok)

end HintedCore

#print axioms HintedCore.close
