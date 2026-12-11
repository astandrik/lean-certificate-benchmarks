import TailWeight

/-! Состояние поиска. Числовые границы приводятся к натуральным числам,
а доказательство соответствия исходному множеству использует точные дроби. -/

namespace Erdos1052Fast

open Finset Erdos1052Tail

def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (((r:ℚ)+1)/r)

theorem weight_pos {U X : Finset ℕ} (F : Forest U) (sub : X ⊆ U) : 0 < weight X := by
  apply Finset.prod_pos
  intro r hr
  have positive : (0:ℚ)<r := by exact_mod_cast (F.hP r (sub hr)).1.pos
  positivity

theorem weight_mono {U X Y : Finset ℕ} (F : Forest U) (hXY : X ⊆ Y) (hYU : Y ⊆ U) :
    weight X ≤ weight Y := by
  apply Finset.prod_le_prod_of_subset_of_one_le hXY
  · intro x hx
    positivity
  · intro y hy _
    have pos : (0:ℚ)<y := by exact_mod_cast (F.hP y (hYU hy)).1.pos
    exact (le_div_iff₀ pos).mpr (by linarith)

structure Problem (U : Finset ℕ) (K H D : ℕ) : Prop where
  forest : Forest U
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ∀ y ∈ U, ¬ c*c ∣ y+1
  allow : ∀ r ∈ U, 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)
  posK : 0 < K
  posH : 0 < H
  scale : 1 < D
  upper : weight U < (K:ℚ)/H
  lower : (K:ℚ)/H * (((D-1:ℕ):ℚ)/D) ≤ weight U

structure SearchState where
  opens : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  lo : ℕ
  deriving Inhabited, Repr, DecidableEq

structure Represents (U X : Finset ℕ) (s : SearchState) : Prop where
  included : X ⊆ U
  before : ∀ x ∈ X, x < s.lo
  after : ∀ r ∈ U \ X, s.lo ≤ r
  labels : s.opens.toFinset = openMembers X
  remaining : ∑ r ∈ U \ X, (r+1).factorization 3 ≤ s.budget
  den_pos : 0 < s.den
  ratio : weight X = (s.num:ℚ)/s.den

def charge3 (n : ℕ) : ℕ :=
  if n % 729 = 0 then 6 else if n % 243 = 0 then 5 else if n % 81 = 0 then 4
  else if n % 27 = 0 then 3 else if n % 9 = 0 then 2 else if n % 3 = 0 then 1 else 0

theorem charge3_le {n : ℕ} (hn : n ≠ 0) : charge3 n ≤ n.factorization 3 := by
  apply (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp
  unfold charge3
  split_ifs <;> norm_num <;> omega

def push (s : SearchState) (y : ℕ) : SearchState :=
  let g := Nat.gcd (y+1) s.den
  ⟨y :: s.opens.filter (fun c ↦ (y+1)%c != 0), s.budget - charge3 (y+1),
   s.num*((y+1)/g), (s.den/g)*y, y+1⟩

theorem weight_insert_ratio {X : Finset ℕ} {s : SearchState} {y : ℕ}
    (hy : y ∉ X) (hpos : 0 < y) (hd : 0 < s.den) (hr : weight X = (s.num:ℚ)/s.den) :
    0 < (push s y).den ∧ weight (insert y X) = ((push s y).num:ℚ)/(push s y).den := by
  let g := Nat.gcd (y+1) s.den
  have gx : g ∣ y+1 := Nat.gcd_dvd_left _ _
  have gd : g ∣ s.den := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos y)
  have dp := Nat.div_pos (Nat.le_of_dvd hd gd) gp
  constructor
  · exact Nat.mul_pos dp hpos
  · have ins : weight (insert y X) = ((y:ℚ)+1)/y * weight X :=
      Finset.prod_insert hy
    rw [ins, hr]
    change _ = ((s.num*((y+1)/g):ℕ):ℚ)/(((s.den/g)*y:ℕ):ℚ)
    push_cast
    rw [Nat.cast_div gx (by exact_mod_cast gp.ne' : (g:ℚ) ≠ 0),
      Nat.cast_div gd (by exact_mod_cast gp.ne' : (g:ℚ) ≠ 0)]
    push_cast
    have d0 : (s.den:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have g0 : (g:ℚ) ≠ 0 := by exact_mod_cast gp.ne'
    have y0 : (y:ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

theorem push_represents {U X : Finset ℕ} {s : SearchState} {y : ℕ}
    (F : Forest U) (h : Represents U X s) (hy : y ∈ U \ X)
    (least : ∀ r ∈ U \ X, y ≤ r) : Represents U (insert y X) (push s y) := by
  obtain ⟨hyU, hyX⟩ := mem_sdiff.mp hy
  have hyp := (F.hP y hyU).1
  have old_lt : ∀ x ∈ X, x < y := fun x hx ↦ (h.before x hx).trans_le (h.after y hy)
  have not_child : ∀ x ∈ insert y X, ¬ y ∣ x+1 := by
    intro x hx hd
    rcases mem_insert.mp hx with rfl | hxx
    · have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hyp (F.hP x hyU).2
        hyp (F.hP x hyU).2 hd
      have := hyp.two_le
      omega
    · have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hyp (F.hP y hyU).2
        (F.hP x (h.included hxx)).1 (F.hP x (h.included hxx)).2 hd
      have := old_lt x hxx
      have := hyp.two_le
      omega
  have rest : U \ (insert y X) = (U \ X).erase y := by ext r; simp; tauto
  have hr := weight_insert_ratio hyX hyp.pos h.den_pos h.ratio
  refine ⟨Finset.insert_subset hyU h.included, ?_, ?_, ?_, ?_, hr.1, hr.2⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.lt_succ_self _
    · exact (old_lt _ hx).trans (Nat.lt_succ_self _)
  · intro r hr
    rw [rest] at hr
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    have := least r hm
    change y+1 ≤ r
    omega
  · ext c
    change c ∈ (y :: s.opens.filter (fun t ↦ (y+1)%t != 0)).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
    have om : c ∈ s.opens ↔ c ∈ openMembers X := by
      rw [← h.labels, List.mem_toFinset]
    rw [om]
    simp only [openMembers, mem_filter]
    constructor
    · rintro (rfl | ⟨⟨hx, hfree⟩, hmod⟩)
      · exact ⟨mem_insert_self _ _, not_child⟩
      · refine ⟨mem_insert_of_mem hx, fun x hxx ↦ ?_⟩
        rcases mem_insert.mp hxx with rfl | hxx
        · exact fun hh ↦ hmod (Nat.mod_eq_zero_of_dvd hh)
        · exact hfree x hxx
    · rintro ⟨hc, hfree⟩
      rcases mem_insert.mp hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hc, fun x hx ↦ hfree x (mem_insert_of_mem hx)⟩,
          fun hh ↦ hfree y (mem_insert_self _ _) (Nat.dvd_of_mod_eq_zero hh)⟩
  · rw [rest]
    have split := Finset.add_sum_erase (U \ X) (fun r ↦ (r+1).factorization 3) hy
    have hv : charge3 (y+1) ≤ (y+1).factorization 3 := charge3_le (by omega)
    have hb := h.remaining
    rw [← split] at hb
    change _ ≤ s.budget - charge3 (y+1)
    omega

end Erdos1052Fast

#print axioms Erdos1052Fast.push_represents
