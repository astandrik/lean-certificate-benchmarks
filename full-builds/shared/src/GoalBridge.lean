import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1
import RootRemoval
import TailWeight
import ResidualFrontier

/-! Сведение исходной H2 к двум конечным окнам для остаточного множества. -/

namespace Erdos1052Window

open Finset
open Erdos1052Root Erdos1052Tail

abbrev Bound : ℕ := 2^128

def Allowed (U : Finset ℕ) : Prop :=
  ∀ r ∈ U, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)

/-- Обязательства конечного вычисления относятся к одному и тому же окну. -/
structure Window (k : ℕ) (U : Finset ℕ) : Prop where
  allowed : Allowed U
  divides : ∃ e : ℕ, (∏ r ∈ U, (r+1)) ∣ 2^e * 3^(2*k-2) * (∏ r ∈ U, r)
  lower : Bound*(9^k*(∏ r ∈ U, r)) ≤ (Bound+1)*(8^k*(∏ r ∈ U, (r+1)))
  upper : 8^k*(∏ r ∈ U, (r+1)) < 9^k*(∏ r ∈ U, r)

theorem extract {k p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hfar : Bound < p) (hp3 : p%3 = 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (aT : Allowed T)
    (E : (2^p+1) * (∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T,r)) :
    ∃ U : Finset ℕ, Window k U := by
  have h400 : 400 < Bound := by decide
  obtain ⟨q, hq, _, _, _, hd, hl, hu⟩ :=
    strip_to_window (D := Bound + 1) hp (by omega) hp3 (by omega) (by omega)
      (Nat.succ_pos _) (by omega) (fun r hr ↦ ⟨(aT r hr).1, (aT r hr).2.1⟩) E
  exact ⟨T.erase q, fun r hr ↦ aT r (mem_of_mem_erase hr), ⟨_, hd⟩, by simpa only
    [Nat.add_sub_cancel] using hl, hu⟩

theorem Window.legacyContext {k : ℕ} {U : Finset ℕ} (W : Window k U) :
    ResidualFrontier.Ctx U (∑ r ∈ U, (r+1).factorization 2) (9^k) (2*8^k) 128 ∧
    (∑ r ∈ U, (r+1).factorization 3) ≤ 2*k-2 := by
  obtain ⟨e, he⟩ := W.divides
  have hp : ∀ r ∈ U, r.Prime ∧ r ≠ 2 := fun r hr ↦ ⟨(W.allowed r hr).1, by
    have := (W.allowed r hr).2.1; omega⟩
  obtain ⟨F, sq⟩ := forest_and_squarefree_of_dvd hp he
  refine ⟨⟨hp, ?_, ?_, by positivity, by positivity, F.s1, F.s3, sq, ?_⟩, ?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left W.upper (by decide : 0 < 2)
  · have h := Nat.mul_le_mul_left 2 W.lower
    dsimp only [Bound] at h
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  · intro y hy hyU
    obtain ⟨_, hry, hbad⟩ := W.allowed y hyU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [mem_insert, mem_singleton] at hbad
    omega
  · exact ternary_ledger_of_dvd (fun r hr ↦ ⟨(W.allowed r hr).1, by
      have := (W.allowed r hr).2.1; omega⟩) he

theorem solution_of_windows
    (two : ∀ p : ℕ, p.Prime → 400 < p → ∀ T : Finset ℕ, Allowed T →
      (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*2)*9^2*(∏ r ∈ T,r) → False)
    (three : ∀ U, ¬ Window 3 U) (four : ∀ U, ¬ Window 4 U) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  refine ⟨Bound, ?_⟩
  intro p hp h400 hp3 k hk2 hk4 T hT hE
  by_contra! far
  obtain ⟨U, W⟩ := extract hp far hp3 hk2 hk4 hT hE
  interval_cases k
  · exact two p hp h400 T hT hE
  · exact three U W
  · exact four U W

end Erdos1052Window

#print axioms Erdos1052Window.solution_of_windows
#print axioms Erdos1052Window.Window.legacyContext
