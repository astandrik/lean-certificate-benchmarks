import Mathlib.FieldTheory.Finite.Basic

/-! Сравнение по модулю простого показателя для исходного баланса. -/

namespace Erdos1052Root

theorem prime_index_congruence {p k A N : ℕ} (hp : p.Prime) (hk : 3*k ≤ p)
    (balance : (2^p+1)*A = 2^(p-3*k)*9^k*N) :
    3*8^k*A ≡ 2*9^k*N [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have powers : 2^(p-3*k) * 8^k = 2^p := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]
  have E : (2^p+1)*8^k*A = 2^p*9^k*N := calc
    _ = ((2^p+1)*A)*8^k := by ring
    _ = (2^(p-3*k)*9^k*N)*8^k := by rw [balance]
    _ = (2^(p-3*k)*8^k)*9^k*N := by ring
    _ = _ := by rw [powers]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := congrArg (fun z : ℕ ↦ (z : ZMod p)) E
  push_cast at h ⊢
  rw [ZMod.pow_card] at h
  convert h using 1
  ring

end Erdos1052Root

#print axioms Erdos1052Root.prime_index_congruence
