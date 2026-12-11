import FermatPalette
import ResidualFrontier
import GapClosedSound

/-! Проверенные остатки исключают только составные метки. -/
namespace FermatPalette

theorem refutes {n : ℕ} (passed : certificate n = true) : ¬ n.Prime := by
  intro prime
  obtain ⟨large,small,miss⟩ : 3<n ∧ n<2^128 ∧ powMod n 16 3 (n-1)≠1 := of_decide_eq_true passed
  have fuel : n-1 < (256:ℕ)^16 := by
    rw [show (256:ℕ)^16=2^128 by norm_num]
    omega
  have computed : powMod n 16 3 (n-1) = 3^(n-1)%n :=
    ResidualFrontier.powModF_eq n 16 3 (n-1) fuel
  have coprime : Nat.Coprime 3 n := (Nat.coprime_primes Nat.prime_three prime).mpr (by omega)
  have flt := Nat.ModEq.pow_totient coprime
  rw [Nat.totient_prime prime] at flt
  change 3^(n-1)%n = 1%n at flt
  exact miss (computed.trans (flt.trans (Nat.mod_eq_of_lt prime.one_lt)))

theorem absent {t : Tree} (proof : Verified t) {y : ℕ} (prime : y.Prime) : contains t y = false := by
  induction proof with
  | empty => rfl
  | @node k l r ck vl vr ihl ihr =>
    have different : y≠k := by intro eq; exact refutes ck (eq ▸ prime)
    simp [contains,different,ihl,ihr]

theorem safe {t : Tree} (proof : Verified t) : PaletteGeneric.PrimeFilter (keep t) := by
  intro y prime allowed
  rw [keep,PaletteOnlyBridge.keep_primes prime allowed,absent proof prime]
  rfl

end FermatPalette

#print axioms FermatPalette.refutes
#print axioms FermatPalette.safe
