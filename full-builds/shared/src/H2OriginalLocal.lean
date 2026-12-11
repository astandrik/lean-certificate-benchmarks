import PrimeSetWeight
import K4Compatible
import RootRemoval
import Modulo
import GoalBridge

/-! Исключение исходного префикса даёт невозможность остаточного состояния для того же решения. -/
namespace H2OriginalLocal
open Finset Erdos1052Fast Erdos1052Window Erdos1052PrimeSetWeight

abbrev Local (U : Finset ℕ) (s : PaletteClosed.SearchState) : Prop :=
  Impossible U (PaletteOnlyBridge.view s)

def Exclusion (H : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ H) = Y → False

theorem represented_prefix {U X : Finset ℕ} {s : PaletteClosed.SearchState} {H : ℕ}
    (rep : Represents U X (PaletteOnlyBridge.view s)) (low : s.lo = H + 1) :
    U.filter (· ≤ H) = X := by
  ext r
  constructor
  · intro h
    obtain ⟨present, small⟩ := mem_filter.mp h
    by_contra absent
    have tail := rep.after r (mem_sdiff.mpr ⟨present, absent⟩)
    change s.lo ≤ r at tail
    omega
  · intro h
    have before := rep.before r h
    change r < s.lo at before
    exact mem_filter.mpr ⟨rep.included h, by omega⟩

theorem of_original_exclusion {H p q : ℕ} {T Y : Finset ℕ} {s : PaletteClosed.SearchState}
    (excluded : Exclusion H Y) (primes : OddPrimes Y)
    (ratio : weight Y = (s.num : ℚ)/s.den) (low : s.lo = H + 1) (within : H < 2^128)
    (hp : p.Prime) (h400 : 400 < p) (h3 : p % 3 = 2) (far : 2^128 < p)
    (allowed : Allowed T)
    (balance : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r))
    (large : 2*p < q) (C : Problem (T.erase q) 6561 4096 PaletteTiles.D) :
    Local (T.erase q) s := by
  intro X rep
  have eq : X = Y := prefix_of_ratio C rep primes ratio
  have kept : T.filter (· ≤ H) = (T.erase q).filter (· ≤ H) := by
    ext r
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hr, small⟩
      exact ⟨⟨by omega, hr⟩, small⟩
    · rintro ⟨⟨_, hr⟩, small⟩
      exact ⟨hr, small⟩
  exact excluded p hp h400 h3 far T allowed balance
    (kept.trans ((represented_prefix rep low).trans eq))

end H2OriginalLocal

#print axioms H2OriginalLocal.represented_prefix
#print axioms H2OriginalLocal.of_original_exclusion
