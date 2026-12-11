import TerminalCuts
import Candidates

/-! Аддитивная граница для реальных терминалов и их семейства кандидатов. -/

namespace Erdos1052Frontier

open Erdos1052Tail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound two_mul_le one_add_le_B B_step)

/-- A terminal has no child outside the known prefix. -/
def tips (P X : Finset ℕ) : Finset ℕ :=
  (P \ X).filter (fun y ↦ ∀ c ∈ P \ X, ¬ c ∣ y+1)

theorem tip_tail_weight {P X : Finset ℕ} (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3) :
    ∏ y ∈ P \ X, (1 + 1 / (y : ℚ)) ≤
    ∏ t ∈ tips P X, ((t : ℚ)+1) / ((t : ℚ)-1) := by
  classical
  let Q := P \ X
  have inP : ∀ {p}, p ∈ Q → p ∈ P := fun h ↦ (Finset.mem_sdiff.mp h).1
  have noOne : 1 ∉ Q := fun h ↦ Nat.not_prime_one (C.hP 1 (inP h)).1
  let g (y : ℕ) := if h : ∃ q ∈ Q, q ∣ y+1 then h.choose else 1
  have gmem (y : ℕ) : g y ∈ Q ↔ ∃ q ∈ Q, q ∣ y+1 := by
    by_cases h : ∃ q ∈ Q, q ∣ y+1
    · exact ⟨fun _ ↦ h, fun _ ↦ by simpa [g,h] using h.choose_spec.1⟩
    · simp [g,h,noOne]
  have gdvd (y : ℕ) (hy : g y ∈ Q) : g y ∣ y+1 := by
    have he := (gmem y).mp hy
    simpa [g,he] using he.choose_spec.2
  have step (y : ℕ) (hy : y ∈ Q) (hc : g y ∈ Q) : 2 * g y ≤ y+1 :=
    two_mul_le (C.hP _ (inP hc)).1 (C.hP _ (inP hc)).2
      (C.hP _ (inP hy)).1 (C.hP _ (inP hy)).2 (gdvd _ hc)
  have eq : Q.filter (fun y ↦ g y ∉ Q) = tips P X := by
    ext y
    simp [tips, Q, gmem]
  rw [← eq]
  apply path_bound g (fun q ↦ ((q : ℚ)+1)/((q : ℚ)-1)) Q.card Q rfl
  · exact fun y hy ↦ (C.hP y (inP hy)).1.pos
  · intro y hy hc
    have a := (C.hP _ (inP hc)).1.two_le
    have b := step y hy hc
    omega
  · intro y hy z hz hc he
    have hc' : g z ∈ Q := he ▸ hc
    exact C.s3 _ (C.hP _ (inP hc)).1 (C.hP _ (inP hc)).2 (h3 _ (inP hc))
      y (inP hy) z (inP hz) (gdvd _ hc) (he ▸ gdvd _ hc')
  · exact fun y hy ↦ one_add_le_B (C.hP y (inP hy)).1.two_le
  · exact fun y hy hc ↦ B_step (C.hP _ (inP hc)).1.two_le (step y hy hc)

/-- Every terminal, not only the least new prime, belongs to a candidate family. -/
theorem tip_factors {P X : Finset ℕ} {b y : ℕ} (C : Forest P) (hX : X ⊆ P)
    (hy : y ∈ tips P X)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ y+1)
    (hb : ∑ q ∈ P \ X, (q+1).factorization 3 ≤ b) :
    ∃ i j : ℕ, ∃ S : Finset ℕ, 0 < i ∧ j ≤ b ∧ S ⊆ openMembers X ∧
      y + 1 = 2^i * 3^j * ∏ c ∈ S, c := by
  obtain ⟨hyQ,hno⟩ := Finset.mem_filter.mp hy
  apply candidate_factors C hX hyQ hsq _ hb
  intro c hc hc2 hc3 hd
  by_contra hx
  have hp := C.s1 c hc hc2 hc3 y (Finset.mem_sdiff.mp hyQ).1 hd
  exact hno c (Finset.mem_sdiff.mpr ⟨hp,hx⟩) hd

theorem forest_deficit {P X : Finset ℕ} (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3)
    (W L : ℚ) (hW : 0 ≤ W) (hL : 0 < L)
    (growth : L ≤ W * ∏ y ∈ P \ X, (1 + 1 / (y : ℚ))) :
    (L-W)/L ≤ ∑ t ∈ tips P X, (2 / ((t : ℚ)+1)) := by
  apply terminal_deficit _ _ _ hL
  · exact fun r hr ↦ (C.hP _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).1.two_le
  · exact growth.trans (mul_le_mul_of_nonneg_left (tip_tail_weight C h3) hW)

/-- Any choice of an open child is injective on its actual parents. -/
theorem open_charge_injective {P X H : Finset ℕ} (C : Forest P) (h3 : ∀ c ∈ P, c ≠ 3)
    (hX : X ⊆ P) (hH : H ⊆ P) (label : ℕ → ℕ)
    (hm : ∀ r ∈ H, label r ∈ openMembers X)
    (hd : ∀ r ∈ H, label r ∣ r+1) :
    Set.InjOn label (H : Set ℕ) := by
  intro a ha b hb he
  have hc : label a ∈ P := hX (Finset.mem_filter.mp (hm a ha)).1
  exact C.s3 _ (C.hP _ hc).1 (C.hP _ hc).2 (h3 _ hc)
    a (hH ha) b (hH hb) (hd a ha) (he ▸ hd b hb)

/-- An empty-child terminal which uses 3 must pay at least one unit. -/
theorem marked_card_le {P X H : Finset ℕ} {b : ℕ} (hH : H ⊆ P \ X)
    (mark : ∀ r ∈ H, 3 ∣ r+1)
    (hb : ∑ r ∈ P \ X, (r+1).factorization 3 ≤ b) : H.card ≤ b := by
  calc
    H.card = ∑ _r ∈ H, 1 := by simp
    _ ≤ ∑ r ∈ H, (r+1).factorization 3 := Finset.sum_le_sum fun r hr ↦
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) (mark r hr)
    _ ≤ ∑ r ∈ P \ X, (r+1).factorization 3 := Finset.sum_le_sum_of_subset hH
    _ ≤ b := hb

theorem mersenne_tips_charge (M : Finset ℕ) (e0 : ℕ)
    (h : ∀ y ∈ M, ∃ e : ℕ, e0 ≤ e ∧ y+1 = 2^e) :
    ∑ y ∈ M, (2 : ℚ)/((y : ℚ)+1) ≤ 4/2^e0 := by
  classical
  let exp := fun y : ℕ ↦ Nat.log2 (y+1)
  have he (y : ℕ) (hy : y ∈ M) : e0 ≤ exp y ∧ y+1 = 2^(exp y) := by
    obtain ⟨e, he, heq⟩ := h y hy
    have hx : exp y = e := by simp [exp,heq]
    exact hx.symm ▸ ⟨he,heq⟩
  have inj : Set.InjOn exp (M : Set ℕ) := by
    intro a ha b hb eq
    have eqa := (he a ha).2
    rw [eq, ← (he b hb).2] at eqa
    omega
  calc
    ∑ y ∈ M, (2 : ℚ)/((y : ℚ)+1) ≤ ∑ e ∈ M.image exp, (2 : ℚ)/2^e := by
      apply assigned_sum_le M (M.image exp) exp _ _
        (fun y hy ↦ Finset.mem_image_of_mem exp hy) inj
      · intro y hy
        have eq : (y : ℚ)+1=(2:ℚ)^(exp y) := by exact_mod_cast (he y hy).2
        rw [eq]
      · intro y _
        positivity
    _ ≤ 4 / 2 ^ e0 := by
      apply mersenne_charge_le
      intro a ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
      exact (he y hy).1

end Erdos1052Frontier

#print axioms Erdos1052Frontier.forest_deficit
#print axioms Erdos1052Frontier.tip_factors
#print axioms Erdos1052Frontier.mersenne_tips_charge
