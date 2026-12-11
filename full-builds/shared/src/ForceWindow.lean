import ForceJoined
import ResidualPaletteReplay

/-! Обязательность 31 для любого остаточного окна k=4 и для исходного множества T при p > 2^128. -/

namespace Force31Result

open Finset Erdos1052Tail Erdos1052Fast Erdos1052Window PaletteOnlyBridge

/-- При отсутствии 31 каждое сертифицированное условное состояние невозможно для U. -/
theorem impossible_of_absence {U : Finset ℕ} (C : Problem U 6561 4096 Force31.D)
    (absent : 31 ∉ U) {s : PaletteClosed.SearchState} (done : Force31.Accept s) : Impossible U (view s) := by
  induction done with
  | found s hit =>
    intro X hX
    have label : 31 ∈ openMembers X := by
      rw [← hX.labels, List.mem_toFinset]
      exact List.contains_iff_mem.mp hit
    exact absent (hX.included (Finset.mem_filter.mp label).1)
  | node s nonzero _ ih =>
    intro X hX
    obtain ⟨y, hy, least, member⟩ := step C hX (Nat.pos_of_ne_zero nonzero)
    apply ih y member (insert y X)
    rw [view_push]
    exact push_represents C.forest hX hy least

/-- Для остаточного множества из окна k=4 простой 31 является обязательным. -/
theorem window_mem_31 {U : Finset ℕ} (w : Window 4 U) : 31 ∈ U := by
  by_contra absent
  obtain ⟨C, hb⟩ := problem_of_window w
  have C4 : Problem U 6561 4096 Force31.D := C
  exact impossible_of_absence C4 absent ForceJobs.from_initial ∅ (start_represents C hb)

/-- В исходном балансе обязателен 31, причём он сохраняется после удаления большого корня. -/
theorem far_window_with_31 {p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hfar : 2^128 < p)
    (hp3 : p % 3 = 2) (allowed : Allowed T)
    (balance : (2^p+1) * (∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r)) :
    ∃ q ∈ T, q.Prime ∧ q % 3 = 2 ∧ 2*p < q ∧ Window 4 (T.erase q) ∧ 31 ∈ T.erase q := by
  have h400 : 400 < 2^128 := by decide
  obtain ⟨q, hq, hqp, hqm, hbig, hd, hl, hu⟩ :=
    Erdos1052Root.strip_to_window (D := Bound + 1) hp (by omega) hp3 (by decide : 1 ≤ 4)
      (by omega) (Nat.succ_pos _) (Nat.succ_le_of_lt hfar) (fun r hr ↦ ⟨(allowed r hr).1, (allowed r hr).2.1⟩) balance
  have W : Window 4 (T.erase q) :=
    ⟨fun r hr ↦ allowed r (mem_of_mem_erase hr), ⟨_, hd⟩, by simpa only [Nat.add_sub_cancel] using hl, hu⟩
  exact ⟨q, hq, hqp, hqm, hbig, W, window_mem_31 W⟩

/-- Следствие той же формулировки H2 при k=4 и p выше границы. -/
theorem h2_far_k4_mem_31 {p k : ℕ} {T : Finset ℕ} (hp : p.Prime) (_h400 : 400 < p)
    (hp3 : p % 3 = 2) (_hk2 : 2 ≤ k) (_hk4 : k ≤ 4) (allowed : Allowed T)
    (balance : (2^p+1) * (∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r))
    (hfar : 2^128 < p) (hk : k = 4) : 31 ∈ T := by
  subst k
  obtain ⟨_, _, _, _, _, _, mem⟩ := far_window_with_31 hp hfar hp3 allowed balance
  exact mem_of_mem_erase mem

end Force31Result

#print axioms Force31Result.window_mem_31
#print axioms Force31Result.far_window_with_31
#print axioms Force31Result.h2_far_k4_mem_31
