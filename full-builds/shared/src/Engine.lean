import Checkpoint

/-! Перебор вычисляет дерево. Доказательство проверяет каждый шаг на том же исходном множестве. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail

def start (b : ℕ) : SearchState := ⟨[], b, 1, 1, 5⟩

theorem start_represents {U : Finset ℕ} {b k h d : ℕ} (C : Problem U k h d)
    (hb : ∑ r ∈ U, (r+1).factorization 3 ≤ b) : Represents U ∅ (start b) := by
  refine ⟨empty_subset _, by simp, ?_, ?_, ?_, by change 0 < 1; decide, ?_⟩
  · intro r hr
    have := (C.allow r (by simpa using hr)).1
    have hp := (C.forest.hP r (by simpa using hr)).1
    change 5 ≤ r
    by_contra! h
    have : r = 4 := by omega
    subst r
    exact absurd hp (by decide)
  · simp [start, openMembers]
  · simpa [start] using hb
  · simp [start, weight]

/-- Критерий отсечения допускает диапазон с ненулевым запасом до нижней границы. -/
structure BranchRule (U : Finset ℕ) (K H D : ℕ) (C : Problem U K H D)
    (margin : SearchState → ℕ) (candidates : SearchState → List ℕ) : Prop where
  step : ∀ {X s}, Represents U X s → 0 < margin s →
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∈ candidates s

/-- Положительное свидетельство: заданное состояние невозможно для множества U. -/
def Impossible (U : Finset ℕ) (s : SearchState) : Prop := ∀ X : Finset ℕ, ¬ Represents U X s

/-- Количество топлива ограничивает глубину. Вера в результат внешней программы не требуется. -/
def replay (margin : SearchState → ℕ) (candidates : SearchState → List ℕ)
    (skip : SearchState → Bool) (fuel : ℕ) : SearchState → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Bool) (fun s ↦ skip s)
    (fun _ rec s ↦ if skip s then true
      else if margin s = 0 then false
      else (candidates s).all (fun y ↦ rec (push s y))) fuel

theorem replay_sound {U : Finset ℕ} {K H D : ℕ} (C : Problem U K H D)
    {margin : SearchState → ℕ} {candidates : SearchState → List ℕ}
    (B : BranchRule U K H D C margin candidates)
    {skip : SearchState → Bool} (cert : ∀ s, skip s = true → Impossible U s) :
    ∀ n s, replay margin candidates skip n s = true → Impossible U s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    exact cert s hs
  | succ n ih =>
    intro s hs X hX
    by_cases known : skip s = true
    · exact cert s known X hX
    · have kn : skip s = false := Bool.eq_false_iff.mpr known
      change (if skip s then true else if margin s = 0 then false
        else (candidates s).all (fun y ↦ replay margin candidates skip n (push s y))) = true at hs
      simp only [kn, Bool.false_eq_true, if_false] at hs
      split at hs
      next => contradiction
      next nz =>
        obtain ⟨y, hy, hmin, hmem⟩ := B.step hX (Nat.pos_of_ne_zero nz)
        have child := (List.all_eq_true.mp hs) y hmem
        exact ih (push s y) child _ (push_represents C.forest hX hy hmin)

end Erdos1052Fast

#print axioms Erdos1052Fast.replay_sound
