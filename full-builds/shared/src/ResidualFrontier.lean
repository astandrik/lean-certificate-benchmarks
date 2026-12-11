import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Fixed-window adaptation of the certified frontier in lefttosolve2/open-math-agents PR 66948
(`d6ad0cf59c3a46c276e08b6218368ff56f6e8bf4`, source by @etgbrown).
The lineage includes the search by @aroth01 and the forest bounds by @adammcarter.
The support here can be a residual subset. Its abundance is bounded by two exact inequalities.
The search threshold is 2^128. The binary count in the state is independent of the lower bound.
-/

namespace ResidualFrontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)

-- Section 1. The checks, as functions that the kernel evaluates cheaply (recursors and binary operations on
-- numerals; small bodies, so that little is copied at each step).

/-- The odd primes below 1000. -/
def PL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- The product of the odd primes below 1000. -/
def PR : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

/-- `powModF v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
noncomputable def powModF (v : ℕ) (f b e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => Nat.mod 1 v)
    (fun _ ih e => Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v) f e

/-- Membership in a list, as a computation on numerals. -/
noncomputable def memF (v : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => cond (Nat.beq v x) true ih) l

/-- The number `v` has a proper divisor in the list `L`. -/
noncomputable def compL (v : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q _ ih => cond (Nat.beq (Nat.mod v q) 0) (cond (Nat.blt q v) true ih) ih) L

/-- Fermat's test to the base 3 fails for the number `v` below `2 ^ 128`. -/
noncomputable def fermatF (v : ℕ) : Bool :=
  cond (Nat.blt v 340282366920938463463374607431768211456) (cond (Nat.beq (powModF v 16 3 (Nat.pred v)) 1) false true) false

/-- A certificate that the number `v` is not prime. -/
noncomputable def compF (v : ℕ) : Bool :=
  cond (Nat.ble v 997) (compL v [3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
    (cond (Nat.beq (Nat.gcd v PR) 1) (fermatF v) true)

/-- A candidate that needs no attention: certainly not prime, or one of the excluded primes. -/
noncomputable def deadF (v : ℕ) : Bool :=
  cond (compF v) true (cond (Nat.ble v 661) (memF v [3, 7, 17, 67, 83, 331, 661]) false)

/-- The least `2 ^ i * w` with `i ≥ 1` above `lo` (when `0 < w`). -/
noncomputable def tOf (lo w : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.div lo w)))) w

/-- One family: its candidate `t - 1` is kept when `lo < t < 2 * lo` and the candidate is not dead. -/
noncomputable def liveT (lo t : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.blt lo t) (cond (Nat.blt t (Nat.mul 2 lo)) (cond (deadF (Nat.pred t)) ih (Nat.pred t :: ih)) ih) ih

/-- The candidates `2 ^ i * w - 1` in `[lo, 2 * lo - 1)` with `w` in `F` that are not dead. -/
noncomputable def liveC (lo : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun w _ ih => cond (Nat.ble w lo) (liveT lo (tOf lo w) ih) ih) F

/-- The least member of a list, if any. -/
noncomputable def minF (l : List ℕ) : Option ℕ :=
  List.rec (motive := fun _ => Option ℕ) none
    (fun v _ ih => Option.rec (motive := fun _ => Option ℕ) (some v)
      (fun u => some (cond (Nat.ble v u) v u)) ih) l

/-- The list without the number `y`. -/
noncomputable def remF (y : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun v _ ih => cond (Nat.beq v y) ih (v :: ih)) l

/-- The open members that do not divide `y1`. -/
noncomputable def keepO (y1 : ℕ) (O : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun c _ ih => cond (Nat.beq (Nat.mod y1 c) 0) ih (c :: ih)) O

/-- The product of the open members that divide `y1`. -/
noncomputable def closedG (y1 : ℕ) (O : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun c _ ih => cond (Nat.beq (Nat.mod y1 c) 0) (Nat.mul c ih) ih) O

/-- One family `w` that stays: it is followed by `y * w` when this is at most `2 ^ 128`. -/
noncomputable def famK (yw w : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.ble yw 340282366920938463463374607431768211456) (w :: yw :: ih) (w :: ih)

/-- One family `w`: it stays when it is coprime to `G` and not divisible by `t3`. -/
noncomputable def famT (y G t3 w : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.beq (Nat.gcd w G) 1) (cond (Nat.beq (Nat.mod w t3) 0) ih (famK (Nat.mul y w) w ih)) ih

/-- The families after `y` has entered: those coprime to `G` and not divisible by `t3`, and their multiples
by `y` up to `2 ^ 128`. -/
noncomputable def famUpd (y G t3 : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun w _ ih => famT y G t3 w ih) F

/-- The length of a list. -/
noncomputable def lenF (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-- A lower bound for the exponent of `2` in `t` (exact up to 128). -/
noncomputable def v2F (t : ℕ) : ℕ := Nat.log2 (Nat.gcd t 340282366920938463463374607431768211456)

/-- A lower bound for the exponent of `3` in `t` (exact up to 3). -/
noncomputable def v3F (t : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod t 27) 0) 3 (cond (Nat.beq (Nat.mod t 9) 0) 2 (cond (Nat.beq (Nat.mod t 3) 0) 1 0))

/-- The weight of the known members alone is already too large. -/
noncomputable def upF (K K' Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 K) Pi) (Nat.mul K' S)

/-- The comparison of `lowF`, with `p2 = 2 ^ m0` and `E` the number of open members plus the ledger. -/
noncomputable def lowG (K K' S Pi N E p2 : ℕ) : Bool :=
  Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.succ p2) K') S) (Nat.pow (Nat.succ N) (Nat.succ E)))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p2) K) Pi) (Nat.pow (Nat.pred N) E)) (Nat.sub N 3))

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
noncomputable def lowF (K K' m0 nO S Pi N b _m : ℕ) : Bool :=
  cond (Nat.ble 5 N) (lowG K K' S Pi N (Nat.add nO b) (Nat.pow 2 m0)) false

/-- Equality of two lists of numbers, as a computation on numerals. -/
noncomputable def eqF (s : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun t => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t)
    (fun a _ ih t => List.rec (motive := fun _ => Bool) false (fun b t' _ => cond (Nat.beq a b) (ih t') false) t) s

/-- The lists of a listed state are those of the current state. -/
noncomputable def inChL (s : List ℕ × List ℕ × List ℕ) (O F l : List ℕ) : Bool :=
  cond (eqF s.1 O) (cond (eqF s.2.1 F) (eqF s.2.2 l) false) false

/-- The numbers of a listed state are those of the current state. A state is `(lo, hi, b, m, S, Pi, O, F, l)`. -/
noncomputable def inChN (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) (S Pi lo hi b m : ℕ) : Bool :=
  cond (Nat.beq s.1 lo) (cond (Nat.beq s.2.1 hi) (cond (Nat.beq s.2.2.1 b) (cond (Nat.beq s.2.2.2.1 m)
    (cond (Nat.beq s.2.2.2.2.1 S) (Nat.beq s.2.2.2.2.2.1 Pi) false) false) false) false) false

/-- The state is one of the listed states. -/
noncomputable def inChF (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun s _ ih => cond (inChN s S Pi lo hi b m) (cond (inChL s.2.2.2.2.2.2 O F l) true ih) ih) Ch

/-- The branch in which `y` is a member: the last step, with the new families `F'`. -/
noncomputable def inB3 (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F' : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  ih (y :: keepO y1 O) F' (Nat.mul y1 S) (Nat.mul y Pi) y1 (Nat.succ (Nat.mul 2 y)) b' (Nat.add m (v2F y1))
    (liveC y1 F')

/-- The branch in which `y` is a member, with `y1 = y + 1` and the new ledger `b'`. -/
noncomputable def inB2 (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  inB3 ih O (famUpd y (closedG y1 O) (Nat.pow 3 (Nat.succ b')) F) S Pi m y y1 b'

/-- The two branches for the least live candidate `y`. -/
noncomputable def splitB (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) (y y1 : ℕ) : Bool :=
  cond (inB2 ih O F S Pi m y y1 (Nat.sub b (v3F y1))) (ih O F S Pi y1 hi b m (remF y l)) false

/-- The step of the search after the three kills: a new window, or the two branches. -/
noncomputable def stepB (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) : Bool :=
  cond (Nat.ble hi 340282366920938463463374607431768211456)
    (Option.rec (motive := fun _ => Bool)
      (ih O F S Pi hi (Nat.pred (Nat.mul 2 hi)) b m (liveC hi F))
      (fun y => splitB ih O F S Pi hi b m l y (Nat.succ y)) (minF l))
    false

/-- The search with fuel `f` from the state `(O, F, S, Pi, lo, hi, b, m, l)`. `O` holds the open members,
`F` the families `3 ^ j * e` up to `2 ^ 128`, `S` and `Pi` the products of the `x + 1` and of the known members
`x`, `lo` is the scan position, `hi` the end of the current window, `l` the live candidates of the window that
are still to be looked at. A state listed in `Ch` is accepted without search. -/
noncomputable def searchF (K K' m0 : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (f : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih O F S Pi lo hi b m l =>
      cond (inChF Ch O F S Pi lo hi b m l) true
        (cond (upF K K' Pi S) true
          (cond (lowF K K' m0 (lenF O) S Pi lo b m) true (stepB ih O F S Pi hi b m l)))) f

-- Section 2. What the functions of Section 1 compute.

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem cond_tt {c a b : Bool} (h : cond c a b = true) : (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem cond_ff {c a : Bool} (h : cond c a false = true) : c = true ∧ a = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem powModF_succ (v f b e : ℕ) :
    powModF v (f + 1) b e = (powModF v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl

theorem powModF_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powModF v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powModF_succ, powModF_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem memF_iff (v : ℕ) : ∀ l : List ℕ, memF v l = true ↔ v ∈ l
  | [] => ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | x :: t => by
    have ih := memF_iff v t
    show cond (Nat.beq v x) true (memF v t) = true ↔ v ∈ x :: t
    rw [List.mem_cons]
    cases hb : Nat.beq v x
    · show memF v t = true ↔ _
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · rw [beq_of_eq h] at hb
          exact absurd hb.symm Bool.false_ne_true
        · exact h
    · exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true hb), fun _ => rfl⟩

theorem compL_prime {p : ℕ} (hp : p.Prime) : ∀ L : List ℕ, (∀ q ∈ L, 1 < q) → compL p L = false
  | [], _ => rfl
  | q :: t, hL => by
    have ih := compL_prime hp t (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    show cond (Nat.beq (Nat.mod p q) 0) (cond (Nat.blt q p) true (compL p t)) (compL p t) = false
    rw [ih]
    cases hb : Nat.beq (Nat.mod p q) 0
    · rfl
    · have hq1 : 1 < q := hL q List.mem_cons_self
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      have hqp : q = p := by
        rcases (Nat.dvd_prime hp).mp hdvd with h | h
        · omega
        · exact h
      have hbl : Nat.blt q p = false := by
        cases h : Nat.blt q p
        · rfl
        · rw [Nat.blt_eq] at h
          omega
      show cond (Nat.blt q p) true false = false
      rw [hbl]
      rfl

theorem PR_eq : PR = PL.prod := by
  decide +kernel

theorem PL_le : ∀ q ∈ PL, q ≤ 997 := by
  decide +kernel

theorem PL_pos : ∀ q ∈ PL, 0 < q := by
  decide +kernel

theorem not_compF {p : ℕ} (hp : p.Prime) : compF p = false := by
  show cond (Nat.ble p 997) (compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
    (cond (Nat.beq (Nat.gcd p PR) 1) (fermatF p) true) = false
  cases hle : Nat.ble p 997
  · have hgt : 997 < p := by
      by_contra hc
      have hb : Nat.ble p 997 = true := Nat.ble_eq_true_of_le (by omega)
      rw [hb] at hle
      exact absurd hle.symm Bool.false_ne_true
    have hcop : Nat.gcd p PR = 1 := by
      have hc : Nat.Coprime p PR := by
        rw [Nat.Prime.coprime_iff_not_dvd hp, PR_eq]
        intro hd
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
        have h1 := Nat.le_of_dvd (PL_pos q hq) hpq
        have h2 := PL_le q hq
        omega
      exact hc
    show cond (Nat.beq (Nat.gcd p PR) 1) (fermatF p) true = false
    rw [beq_of_eq hcop]
    show cond (Nat.blt p 340282366920938463463374607431768211456) (cond (Nat.beq (powModF p 16 3 (Nat.pred p)) 1) false true)
      false = false
    cases hlt : Nat.blt p 340282366920938463463374607431768211456
    · rfl
    · have hlt' : p < 340282366920938463463374607431768211456 := by
        rw [Nat.blt_eq] at hlt
        exact hlt
      have hfuel : p - 1 < 256 ^ 16 := by
        have e : (256 : ℕ) ^ 16 = 340282366920938463463374607431768211456 := by norm_num
        rw [e]
        omega
      have hfer : 3 ^ (p - 1) % p = 1 := by
        have hcop3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
        have h := Nat.ModEq.pow_totient hcop3
        rw [Nat.totient_prime hp] at h
        have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        have h' : 3 ^ (p - 1) % p = 1 % p := h
        rw [h', h1]
      have hpm : powModF p 16 3 (Nat.pred p) = 1 := by
        show powModF p 16 3 (p - 1) = 1
        rw [powModF_eq p 16 3 (p - 1) hfuel, hfer]
      show cond (Nat.beq (powModF p 16 3 (Nat.pred p)) 1) false true = false
      rw [hpm]
      rfl
  · show compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] = false
    exact compL_prime hp _ (by decide)

theorem not_deadF {p : ℕ} (hp : p.Prime) (hY : p ∉ ([3, 7, 17, 67, 83, 331, 661] : List ℕ)) :
    deadF p = false := by
  show cond (compF p) true (cond (Nat.ble p 661) (memF p [3, 7, 17, 67, 83, 331, 661]) false) = false
  rw [not_compF hp]
  have hm : memF p [3, 7, 17, 67, 83, 331, 661] = false := by
    cases h : memF p [3, 7, 17, 67, 83, 331, 661]
    · rfl
    · exact absurd ((memF_iff p _).mp h) hY
  show cond (Nat.ble p 661) (memF p [3, 7, 17, 67, 83, 331, 661]) false = false
  rw [hm]
  cases Nat.ble p 661 <;> rfl

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem tOf_eq {lo w i t : ℕ} (hw : 0 < w) (hwN : w ≤ lo) (ht : t = 2 ^ i * w) (h1 : lo < t) (h2 : t < 2 * lo) :
    tOf lo w = t :=
  pow_window hw hwN ht h1 h2

theorem liveT_sub {lo t v : ℕ} {ih : List ℕ} (h : v ∈ liveT lo t ih) :
    v ∈ ih ∨ (v = Nat.pred t ∧ lo < t ∧ t < 2 * lo) := by
  unfold liveT at h
  cases h1 : Nat.blt lo t
  · rw [h1] at h
    exact Or.inl h
  · rw [h1] at h
    cases h2 : Nat.blt t (Nat.mul 2 lo)
    · rw [h2] at h
      exact Or.inl h
    · rw [h2] at h
      cases h3 : deadF (Nat.pred t)
      · rw [h3] at h
        rcases List.mem_cons.mp h with h | h
        · rw [Nat.blt_eq] at h1 h2
          exact Or.inr ⟨h, h1, h2⟩
        · exact Or.inl h
      · rw [h3] at h
        exact Or.inl h

theorem liveT_mem {lo t : ℕ} {ih : List ℕ} (h1 : lo < t) (h2 : t < 2 * lo) (h3 : deadF (Nat.pred t) = false) :
    Nat.pred t ∈ liveT lo t ih := by
  have e1 : Nat.blt lo t = true := by
    rw [Nat.blt_eq]
    exact h1
  have e2 : Nat.blt t (Nat.mul 2 lo) = true := by
    rw [Nat.blt_eq]
    exact h2
  unfold liveT
  rw [e1, e2, h3]
  exact List.mem_cons_self

theorem liveT_mono {lo t v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ liveT lo t ih := by
  unfold liveT
  cases Nat.blt lo t
  · exact h
  · cases Nat.blt t (Nat.mul 2 lo)
    · exact h
    · cases deadF (Nat.pred t)
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem liveC_cons (lo w : ℕ) (t : List ℕ) :
    liveC lo (w :: t) = cond (Nat.ble w lo) (liveT lo (tOf lo w) (liveC lo t)) (liveC lo t) := rfl

theorem liveC_mem {lo : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → w ≤ lo → lo < tOf lo w → tOf lo w < 2 * lo →
    deadF (Nat.pred (tOf lo w)) = false → Nat.pred (tOf lo w) ∈ liveC lo F
  | [], _, h, _, _, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, hw, h1, h2, h3 => by
    rw [liveC_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, Nat.ble_eq_true_of_le hw]
      exact liveT_mem h1 h2 h3
    · have ih := liveC_mem t h hw h1 h2 h3
      cases Nat.ble x lo
      · exact ih
      · exact liveT_mono ih

theorem liveC_sub {lo : ℕ} : ∀ (F : List ℕ) {v : ℕ}, v ∈ liveC lo F → lo ≤ v ∧ v + 1 < 2 * lo
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [liveC_cons] at h
    cases hx : Nat.ble x lo
    · rw [hx] at h
      exact liveC_sub t h
    · rw [hx] at h
      rcases liveT_sub h with h | ⟨hv, h1, h2⟩
      · exact liveC_sub t h
      · rw [hv, Nat.pred_eq_sub_one]
        omega

theorem minF_cons (v : ℕ) (t : List ℕ) : minF (v :: t) =
    Option.rec (motive := fun _ => Option ℕ) (some v) (fun u => some (cond (Nat.ble v u) v u)) (minF t) := rfl

theorem minF_none : ∀ l : List ℕ, minF l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have h' : some v = none := h
      exact absurd h' (by simp)
    | some u =>
      rw [hm] at h
      have h' : some (cond (Nat.ble v u) v u) = none := h
      exact absurd h' (by simp)

theorem minF_some : ∀ (l : List ℕ) (y : ℕ), minF l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by
    have h' : (none : Option ℕ) = some y := h
    exact absurd h' (by simp)
  | v :: t, y, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have ht := minF_none t hm
      have e : v = y := Option.some.inj h
      rw [← e, ht]
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    | some u =>
      rw [hm] at h
      obtain ⟨hut, hmin⟩ := minF_some t u hm
      have e : cond (Nat.ble v u) v u = y := Option.some.inj h
      cases hb : Nat.ble v u
      · rw [hb] at e
        have e' : u = y := e
        have huv : ¬ v ≤ u := fun hle => by
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact absurd hb Bool.false_ne_true.symm
        rw [← e']
        refine ⟨List.mem_cons_of_mem _ hut, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hmin w h1
      · rw [hb] at e
        have e' : v = y := e
        have hvu : v ≤ u := Nat.le_of_ble_eq_true hb
        rw [← e']
        refine ⟨List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hvu.trans (hmin w h1)

theorem remF_cons (y v : ℕ) (t : List ℕ) :
    remF y (v :: t) = cond (Nat.beq v y) (remF y t) (v :: remF y t) := rfl

theorem mem_remF {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ l → v ≠ y → v ∈ remF y l
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: t, v, h, hne => by
    rw [remF_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, beq_false_of_ne hne]
      exact List.mem_cons_self
    · have ih := mem_remF t h hne
      cases Nat.beq x y
      · exact List.mem_cons_of_mem _ ih
      · exact ih

theorem remF_sub {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ remF y l → v ∈ l ∧ v ≠ y
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [remF_cons] at h
    cases hb : Nat.beq x y
    · rw [hb] at h
      rcases List.mem_cons.mp h with h | h
      · refine ⟨by rw [h]; exact List.mem_cons_self, fun e => ?_⟩
        rw [← h, e, Nat.beq_refl] at hb
        exact absurd hb Bool.false_ne_true.symm
      · exact ⟨List.mem_cons_of_mem _ (remF_sub t h).1, (remF_sub t h).2⟩
    · rw [hb] at h
      exact ⟨List.mem_cons_of_mem _ (remF_sub t h).1, (remF_sub t h).2⟩

theorem keepO_eq (y1 : ℕ) : ∀ O : List ℕ, keepO y1 O = O.filter (fun c => (y1 % c != 0))
  | [] => rfl
  | c :: t => by
    show cond (Nat.beq (Nat.mod y1 c) 0) (keepO y1 t) (c :: keepO y1 t) = _
    rw [keepO_eq y1 t, List.filter_cons]
    cases hb : Nat.beq (Nat.mod y1 c) 0
    · have hne : (y1 % c != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        rw [beq_of_eq (show Nat.mod y1 c = 0 from h0)] at hb
        exact absurd hb Bool.false_ne_true.symm
      rw [if_pos hne]
      rfl
    · have h0 : y1 % c = 0 := Nat.eq_of_beq_eq_true hb
      have hne : ¬ ((y1 % c != 0) = true) := by
        rw [bne_iff_ne]
        exact fun h => h h0
      rw [if_neg hne]
      rfl

theorem closedG_dvd {y1 c : ℕ} (hc : c.Prime) : ∀ O : List ℕ, (∀ x ∈ O, x.Prime) → c ∣ closedG y1 O →
    c ∈ O ∧ c ∣ y1
  | [], _, h => absurd (show c ∣ 1 from h) hc.not_dvd_one
  | x :: t, hO, h => by
    have hx : x.Prime := hO x List.mem_cons_self
    have ht : ∀ z ∈ t, z.Prime := fun z hz => hO z (List.mem_cons_of_mem _ hz)
    have h' : c ∣ cond (Nat.beq (Nat.mod y1 x) 0) (Nat.mul x (closedG y1 t)) (closedG y1 t) := h
    cases hb : Nat.beq (Nat.mod y1 x) 0
    · rw [hb] at h'
      obtain ⟨h1, h2⟩ := closedG_dvd hc t ht h'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [hb] at h'
      have hx0 : y1 % x = 0 := Nat.eq_of_beq_eq_true hb
      rcases (Nat.Prime.dvd_mul hc).mp (show c ∣ x * closedG y1 t from h') with h1 | h1
      · have e := (Nat.prime_dvd_prime_iff_eq hc hx).mp h1
        rw [e]
        exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hx0⟩
      · obtain ⟨h2, h3⟩ := closedG_dvd hc t ht h1
        exact ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem famT_mono {y G t3 w v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ famT y G t3 w ih := by
  unfold famT
  cases Nat.beq (Nat.gcd w G) 1
  · exact h
  · cases Nat.beq (Nat.mod w t3) 0
    · unfold famK
      cases Nat.ble (Nat.mul y w) 340282366920938463463374607431768211456
      · exact List.mem_cons_of_mem _ h
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact h

theorem famT_mem {y G t3 w : ℕ} {ih : List ℕ} (h1 : Nat.gcd w G = 1) (h2 : w % t3 ≠ 0) :
    w ∈ famT y G t3 w ih ∧ (y * w ≤ 340282366920938463463374607431768211456 → y * w ∈ famT y G t3 w ih) := by
  unfold famT
  rw [beq_of_eq h1, beq_false_of_ne (show Nat.mod w t3 ≠ 0 from h2)]
  unfold famK
  cases hb : Nat.ble (Nat.mul y w) 340282366920938463463374607431768211456
  · refine ⟨List.mem_cons_self, fun hle => ?_⟩
    have hb' : Nat.ble (Nat.mul y w) 340282366920938463463374607431768211456 = true := Nat.ble_eq_true_of_le hle
    rw [hb'] at hb
    exact absurd hb Bool.false_ne_true.symm
  · exact ⟨List.mem_cons_self, fun _ => List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem famUpd_cons (y G t3 w : ℕ) (t : List ℕ) :
    famUpd y G t3 (w :: t) = famT y G t3 w (famUpd y G t3 t) := rfl

theorem famUpd_mem {y G t3 : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → Nat.gcd w G = 1 → w % t3 ≠ 0 →
    w ∈ famUpd y G t3 F ∧ (y * w ≤ 340282366920938463463374607431768211456 → y * w ∈ famUpd y G t3 F)
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, h1, h2 => by
    rw [famUpd_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h]
      exact famT_mem h1 h2
    · obtain ⟨a, b⟩ := famUpd_mem t h h1 h2
      exact ⟨famT_mono a, fun hle => famT_mono (b hle)⟩

theorem lenF_eq : ∀ l : List ℕ, lenF l = l.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (lenF_eq t)

theorem v2F_le {t : ℕ} (ht : t ≠ 0) : v2F t ≤ t.factorization 2 := by
  have hg : Nat.gcd t 340282366920938463463374607431768211456 ∣ 2 ^ 128 := by
    have e : (2 : ℕ) ^ 128 = 340282366920938463463374607431768211456 := by norm_num
    rw [e]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
  have hv : v2F t = k := by
    show Nat.log2 (Nat.gcd t 340282366920938463463374607431768211456) = k
    rw [hk, Nat.log2_two_pow]
  rw [hv]
  refine (Nat.prime_two.pow_dvd_iff_le_factorization ht).mp ?_
  rw [← hk]
  exact Nat.gcd_dvd_left _ _

theorem v3F_le {t : ℕ} (ht : t ≠ 0) : v3F t ≤ t.factorization 3 := by
  have key : ∀ k : ℕ, 3 ^ k ∣ t → k ≤ t.factorization 3 := fun k h =>
    (Nat.prime_three.pow_dvd_iff_le_factorization ht).mp h
  show cond (Nat.beq (Nat.mod t 27) 0) 3 (cond (Nat.beq (Nat.mod t 9) 0) 2
    (cond (Nat.beq (Nat.mod t 3) 0) 1 0)) ≤ _
  cases h27 : Nat.beq (Nat.mod t 27) 0
  · cases h9 : Nat.beq (Nat.mod t 9) 0
    · cases h3 : Nat.beq (Nat.mod t 3) 0
      · exact Nat.zero_le _
      · have hd : 3 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
        exact key 1 (by rw [pow_one]; exact hd)
    · have hd : 9 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h9)
      exact key 2 (by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
  · have hd : 27 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h27)
    exact key 3 (by rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact hd)

theorem eqF_eq : ∀ (s t : List ℕ), eqF s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | a :: s, b :: t, h => by
    have h' : cond (Nat.beq a b) (eqF s t) false = true := h
    obtain ⟨hb, hr⟩ := cond_ff h'
    rw [Nat.eq_of_beq_eq_true hb, eqF_eq s t hr]

theorem inChF_mem : ∀ (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    {O F : List ℕ} {S Pi lo hi b m : ℕ} {l : List ℕ},
    inChF Ch O F S Pi lo hi b m l = true → (lo, hi, b, m, S, Pi, O, F, l) ∈ Ch
  | [], _, _, _, _, _, _, _, _, _, h => absurd h Bool.false_ne_true
  | (s1, s2, s3, s4, s5, s6, s7, s8, s9) :: t, O, F, S, Pi, lo, hi, b, m, l, h => by
    have h' : cond (inChN (s1, s2, s3, s4, s5, s6, s7, s8, s9) S Pi lo hi b m)
        (cond (inChL (s7, s8, s9) O F l) true (inChF t O F S Pi lo hi b m l))
        (inChF t O F S Pi lo hi b m l) = true := h
    rcases cond_tt h' with ⟨hn, h2⟩ | ⟨-, h2⟩
    · rcases cond_tt h2 with ⟨hl, -⟩ | ⟨-, h3⟩
      · have hn' : cond (Nat.beq s1 lo) (cond (Nat.beq s2 hi) (cond (Nat.beq s3 b) (cond (Nat.beq s4 m)
            (cond (Nat.beq s5 S) (Nat.beq s6 Pi) false) false) false) false) false = true := hn
        obtain ⟨e1, hn'⟩ := cond_ff hn'
        obtain ⟨e2, hn'⟩ := cond_ff hn'
        obtain ⟨e3, hn'⟩ := cond_ff hn'
        obtain ⟨e4, hn'⟩ := cond_ff hn'
        obtain ⟨e5, e6⟩ := cond_ff hn'
        have hl' : cond (eqF s7 O) (cond (eqF s8 F) (eqF s9 l) false) false = true := hl
        obtain ⟨f1, hl'⟩ := cond_ff hl'
        obtain ⟨f2, f3⟩ := cond_ff hl'
        rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, Nat.eq_of_beq_eq_true e3,
          Nat.eq_of_beq_eq_true e4, Nat.eq_of_beq_eq_true e5, Nat.eq_of_beq_eq_true e6,
          eqF_eq _ _ f1, eqF_eq _ _ f2, eqF_eq _ _ f3]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (inChF_mem t h3)
    · exact List.mem_cons_of_mem _ (inChF_mem t h2)

theorem searchF_succ (K K' m0 : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (f : ℕ)
    (O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) :
    searchF K K' m0 Ch (f + 1) O F S Pi lo hi b m l =
      cond (inChF Ch O F S Pi lo hi b m l) true
        (cond (upF K K' Pi S) true
          (cond (lowF K K' m0 (lenF O) S Pi lo b m) true
            (stepB (searchF K K' m0 Ch f) O F S Pi hi b m l))) := rfl

-- Section 3. The setting and the state of the search. The list `X` of the known members does not occur in
-- the functions of Section 1: it is only used in the proofs.

/-- The open members of `X`: those dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOkA (K K' Pi S : ℕ) : Bool := Nat.ble (2 * K * Pi) (K' * S)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (K K' m0 : ℕ) (O : List ℕ) (S Pi N b _m : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ m0 + 1) * K' * S * (N + 1) ^ (O.length + b + 1))
      (2 * 2 ^ m0 * K * Pi * (N - 1) ^ (O.length + b) * (N - 3))

/-- What is known about the set `P` of primes: the fixed abundance window and the successor laws. -/
structure Ctx (P : Finset ℕ) (d K K' m0 : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : K' * (∏ p ∈ P, (p + 1)) < 2 * K * (∏ p ∈ P, p)
  lower : 2 ^ m0 * (2 * K) * (∏ p ∈ P, p) ≤ (2 ^ m0 + 1) * K' * (∏ p ∈ P, (p + 1))
  hK0 : 0 < K
  hK'0 : 0 < K'
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hY0 : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P

/-- The state: the members of `X` are in `P`, every member of `P` below `N` is in `X`, the members of `P`
outside `X` use at most `b` units of the 3-adic ledger, and `m` plus their 2-adic count is at most `d`. -/
def St (P : Finset ℕ) (d : ℕ) (X : List ℕ) (N b m : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ p ∈ P, p < N → p ∈ X) ∧
    ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 3 ≤ b ∧
    m + ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 2 ≤ d

theorem st_incl {P : Finset ℕ} {d : ℕ} {X : List ℕ} {b m y : ℕ} (h : St P d X y b m) (hy : y ∈ P)
    (hyX : y ∉ X) : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := by
  classical
  obtain ⟨hXP, hXn, hcl, hb, hm⟩ := h
  have hmem : y ∈ P.filter (fun p => p ∉ X) := Finset.mem_filter.mpr ⟨hy, hyX⟩
  have hset : P.filter (fun p => p ∉ y :: X) = (P.filter (fun p => p ∉ X)).erase y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
    tauto
  have hsum3 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 3) hmem
  have hsum2 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 2) hmem
  have hv3 : v3F (y + 1) ≤ (y + 1).factorization 3 := v3F_le (by omega)
  have hv2 : v2F (y + 1) ≤ (y + 1).factorization 2 := v2F_le (by omega)
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, fun p hp hpN => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]
      exact hy
    · exact hXP x h1
  · by_cases hpy : p = y
    · rw [hpy]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl p hp (by omega))
  · rw [hset]
    omega
  · rw [hset]
    omega

theorem st_mono {P : Finset ℕ} {d : ℕ} {X : List ℕ} {N N' b m : ℕ} (h : St P d X N b m)
    (hN : ∀ p ∈ P, N ≤ p → p < N' → p ∈ X) : St P d X N' b m := by
  refine ⟨h.1, h.2.1, fun p hp hpN' => ?_, h.2.2.2⟩
  by_cases hpN : p < N
  · exact h.2.2.1 p hp hpN
  · exact hN p hp (by omega) hpN'

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && X.all (fun x => (x + 1) % c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem opens_cons_keep {X : List ℕ} {y : ℕ} (hy : 2 ≤ y) (hX : ∀ x ∈ X, ¬ y ∣ x + 1) :
    opens (y :: X) = y :: keepO (y + 1) (opens X) := by
  have hall : ((y :: X).all (fun x => (x + 1) % y != 0)) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [bne_iff_ne]
    intro h0
    have hd : y ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1] at hd
      have h2 := (Nat.dvd_add_right (dvd_refl y)).mp hd
      have h3 := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hX x h1 hd
  rw [opens_cons, keepO_eq]
  unfold opensCons
  rw [if_pos hall]
  rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem upF_eq (K K' Pi S : ℕ) : upF K K' Pi S = upOkA K K' Pi S := rfl

theorem lowF_eq (K K' m0 : ℕ) (O : List ℕ) (S Pi N b m : ℕ) :
    lowF K K' m0 (lenF O) S Pi N b m = lowOkA K K' m0 O S Pi N b m := by
  unfold lowF lowOkA lowG
  rw [lenF_eq]
  cases Nat.ble 5 N <;> rfl

/-- The list `F` holds every family `3 ^ j * e` up to `2 ^ 128` with `j ≤ b` and `e` a product of distinct
open members of `X`. -/
def Fcomp (F X : List ℕ) (b : ℕ) : Prop :=
  ∀ j e : ℕ, j ≤ b → (∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X) → (∀ c : ℕ, c.Prime → ¬ c * c ∣ e) →
    3 ^ j * e ≤ 340282366920938463463374607431768211456 → 3 ^ j * e ∈ F

def initialFamilies (b : ℕ) : List ℕ := (List.range (b + 1)).map (fun j => 3 ^ j)

theorem fcomp_init (b : ℕ) : Fcomp (initialFamilies b) [] b := by
  intro j e hj hopen _ _
  have he : e = 1 := by
    by_contra hne
    obtain ⟨c, hc, hce⟩ := Nat.exists_prime_and_dvd hne
    exact absurd (hopen c hc hce) List.not_mem_nil
  rw [he, Nat.mul_one]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

theorem fcomp_incl {X F : List ℕ} {b b' y : ℕ} (hF : Fcomp F X b) (hb : b' ≤ b)
    (hXp : ∀ x ∈ X, x.Prime) (h3 : ∀ x ∈ X, x ≠ 3) (hO : opens (y :: X) = y :: keepO (y + 1) (opens X))
    (hyp : y.Prime) :
    Fcomp (famUpd y (closedG (y + 1) (opens X)) (3 ^ (b' + 1)) F) (y :: X) b' := by
  intro j e hj hopen hsq hcap
  rw [hO] at hopen
  have hOp : ∀ c ∈ opens X, c.Prime := fun c hc => hXp c (List.mem_filter.mp hc).1
  have hO3 : ∀ c ∈ opens X, c ≠ 3 := fun c hc => h3 c (List.mem_filter.mp hc).1
  have key : ∀ e0 : ℕ, (∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X)) →
      (∀ c : ℕ, c.Prime → ¬ c * c ∣ e0) → 3 ^ j * e0 ≤ 340282366920938463463374607431768211456 →
      3 ^ j * e0 ∈ F ∧ Nat.gcd (3 ^ j * e0) (closedG (y + 1) (opens X)) = 1 ∧
        (3 ^ j * e0) % 3 ^ (b' + 1) ≠ 0 := by
    intro e0 h0 hs0 hc0
    have hk : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ opens X ∧ ¬ c ∣ y + 1 := by
      intro c hc hce
      have hm := h0 c hc hce
      rw [keepO_eq, List.mem_filter, bne_iff_ne] at hm
      exact ⟨hm.1, fun hd => hm.2 (Nat.mod_eq_zero_of_dvd hd)⟩
    refine ⟨hF j e0 (hj.trans hb) (fun c hc hce => (hk c hc hce).1) hs0 hc0, ?_, ?_⟩
    · refine Nat.coprime_of_dvd fun c hc hcw hcG => ?_
      obtain ⟨hcO, hcy⟩ := closedG_dvd hc (opens X) hOp hcG
      rcases (Nat.Prime.dvd_mul hc).mp hcw with h | h
      · exact hO3 c hcO ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
      · exact (hk c hc h).2 hcy
    · intro hmod
      have hdvd : 3 ^ (b' + 1) ∣ 3 ^ j * e0 := Nat.dvd_of_mod_eq_zero hmod
      have h3e : 3 ∣ e0 := by
        have h1 : 3 ^ (j + 1) ∣ 3 ^ j * e0 := (pow_dvd_pow 3 (by omega)).trans hdvd
        rw [pow_succ] at h1
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      exact hO3 3 (hk 3 Nat.prime_three h3e).1 rfl
  by_cases hye : y ∣ e
  · obtain ⟨e0, rfl⟩ := hye
    have hyne : ¬ y ∣ e0 := fun hd => hsq y hyp (Nat.mul_dvd_mul_left y hd)
    have h0 : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc (hce.mul_left y)) with h | h
      · rw [h] at hce
        exact absurd hce hyne
      · exact h
    have hs0 : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e0 := fun c hc hcc => hsq c hc (hcc.mul_left y)
    have hle : 3 ^ j * e0 ≤ 3 ^ j * (y * e0) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hyp.pos)
    obtain ⟨hmem, hg, hm⟩ := key e0 h0 hs0 (hle.trans hcap)
    have e' : 3 ^ j * (y * e0) = y * (3 ^ j * e0) := by ring
    rw [e'] at hcap ⊢
    exact (famUpd_mem F hmem hg hm).2 hcap
  · have h0 : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc hce) with h | h
      · rw [h] at hce
        exact absurd hce hye
      · exact h
    obtain ⟨hmem, hg, hm⟩ := key e h0 hsq hcap
    exact (famUpd_mem F hmem hg hm).1

-- Section 4. The window lemma: a member of `P` in the window `[N, 2 * N - 1)` outside `X` is a live
-- candidate.

theorem cand_mem {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X F : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hF : Fcomp F X b) (hNcap : N ≤ 340282366920938463463374607431768211456) {p : ℕ} (hp : p ∈ P)
    (hpN : N ≤ p) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ liveC N F := by
  obtain ⟨hXP, hXn, hcl, hb, -⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, e, he, hje⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : e ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hje]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ e → c ≠ 2 ∧ c ≠ 3 := fun c _ hce =>
    ⟨fun h2 => hu (by rw [hje]; exact (h2 ▸ hce).mul_left _), fun hz => he (hz ▸ hce)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X := fun c hc hce => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hce
    have hcp : c ∣ p + 1 := hce.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e := fun c hc hcc => by
    obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
    exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd)
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * e, by rw [hiu, hje]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * e := Nat.pos_of_ne_zero (by rw [← hje]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * e) := by rw [hiu, hje]
  have hwN : 3 ^ j * e ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * e) ≤ 2 ^ i * (3 ^ j * e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hjb : j ≤ b := by
    have h1 : j ≤ (p + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hjdvd
    have h2 : (p + 1).factorization 3 ≤ ∑ q ∈ P.filter (fun q => q ∉ X), (q + 1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hp, hpX⟩)
    omega
  have hwF : 3 ^ j * e ∈ F := hF j e hjb hopen hsq (hwN.trans hNcap)
  have ht : tOf N (3 ^ j * e) = p + 1 := tOf_eq hw0 hwN hpw (by omega) hpN'
  have hdead : deadF p = false := not_deadF hpp (fun hm => C.hY0 p hm hp)
  have hres := liveC_mem F hwF hwN (by rw [ht]; omega) (by rw [ht]; exact hpN') (by rw [ht]; exact hdead)
  rw [ht] at hres
  exact hres

-- Section 5. The two contradictions.

theorem up_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : upOkA K K' X.prod (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -, -⟩ := h
  simp only [upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hUpper := C.upper
  rw [← h1, ← h2] at hUpper
  apply (not_le_of_gt hUpper)
  calc
    2 * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = (∏ p ∈ P \ X.toFinset, p) * (2 * K * X.prod) := by ring
    _ ≤ (∏ p ∈ P \ X.toFinset, (p + 1)) * (K' * succProd X) := Nat.mul_le_mul hQ hchk
    _ = K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring

theorem lower_weight {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ m0) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : (2 : ℚ) ^ m0 * (2 * (K : ℚ)) * (∏ p ∈ P, (p : ℚ)) ≤
      ((2 : ℚ) ^ m0 + 1) * K' * (∏ p ∈ P, ((p : ℚ) + 1)) := by
    have h := (Nat.cast_le (α := ℚ)).mpr C.lower
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m0 := by positivity
  rw [e]
  field_simp
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {K K' mm S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi) (hK : 0 < K)
    (h : (2 ^ mm + 1) * K' * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ mm * K * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have h2 : (0 : ℚ) < (2 : ℚ) ^ mm := by positivity
  have e : (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3))) =
      (((2 : ℚ) ^ mm + 1) * K' * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ mm * (K : ℚ) * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ)) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, pow_succ]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : lowOkA K K' m0 (opens X) (succProd X) X.prod N b m = true) : False := by
  obtain ⟨hXP, hXn, hcl, hb, hm2⟩ := h
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with 3 | q + 1: at most b of them, by the ledger
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ b := by
    have hsub : (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1) ⊆ P.filter (fun p => p ∉ X) :=
      fun q hq => hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card
        = ∑ _q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 :=
          Finset.sum_le_sum fun q hq => Nat.one_le_of_lt
            (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ P.filter (fun p => p ∉ X), (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ b := hb
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    exact mul_le_mul hprodA
      (mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _))
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := lower_weight C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq (K := K) (K' := K') (mm := m0) (E := (opens X).length + b) hN5 hPipos C.hK0 hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 + 1 / (2 : ℚ) ^ m0) * ((K' : ℚ) / K) by positivity)
  apply (not_lt_of_ge hbal)
  exact h2.trans_lt (by simpa only [mul_assoc] using hfin)

-- Section 6. The search is sound.

/-- The state `(O, F, S, Pi, lo, hi, b, l)` of the search describes the list `X` of the known members. -/
def Link (P : Finset ℕ) (X O F : List ℕ) (S Pi lo hi b : ℕ) (l : List ℕ) : Prop :=
  O = opens X ∧ S = succProd X ∧ Pi = X.prod ∧ (∀ x ∈ X, x < lo) ∧ Fcomp F X b ∧
    (∀ p ∈ P, lo ≤ p → p < hi → p ∉ X → p ∈ l) ∧ (∀ v ∈ l, lo ≤ v ∧ v < hi) ∧ 1 ≤ lo ∧ lo ≤ hi

/-- The state `s = (lo, hi, b, m, S, Pi, O, F, l)` cannot occur. -/
def Dead (P : Finset ℕ) (d : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) : Prop :=
  ∀ X : List ℕ, Link P X s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.1 s.2.1 s.2.2.1
    s.2.2.2.2.2.2.2.2 → St P d X s.1 s.2.2.1 s.2.2.2.1 → False

theorem sound {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s) :
    ∀ (f : ℕ) (X O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ),
      Link P X O F S Pi lo hi b l → searchF K K' m0 Ch f O F S Pi lo hi b m l = true →
      St P d X lo b m → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => absurd h Bool.false_ne_true
  | f + 1, X, O, F, S, Pi, lo, hi, b, m, l, hL, h, hs => by
    rw [searchF_succ] at h
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact hCh _ (inChF_mem Ch hc) X hL hs
    obtain ⟨hO, hS, hPi, hXlo, hF, hI, hII, hlo1, hlohi⟩ := hL
    subst hO hS hPi
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact up_kill C hs (by rw [← upF_eq]; exact hc)
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact low_kill C hs (by rw [← lowF_eq]; exact hc)
    unfold stepB at h
    obtain ⟨hcap, h⟩ := cond_ff h
    have hhi : hi ≤ 340282366920938463463374607431768211456 := Nat.le_of_ble_eq_true hcap
    cases hmin : minF l with
    | none =>
      rw [hmin] at h
      have hl : l = [] := minF_none l hmin
      have hs' : St P d X hi b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have hpl := hI p hp h1 h2 hpX
        rw [hl] at hpl
        exact absurd hpl List.not_mem_nil
      refine sound C Ch hCh f X (opens X) F (succProd X) X.prod hi (Nat.pred (Nat.mul 2 hi)) b m (liveC hi F)
        ⟨rfl, rfl, rfl, fun x hx => lt_of_lt_of_le (hXlo x hx) hlohi, hF, fun p hp h1 h2 hpX => ?_,
          fun v hv => ?_, by omega, ?_⟩ h hs'
      · have h2' : p < 2 * hi - 1 := h2
        exact cand_mem C hs' hF hhi hp h1 (by omega) hpX
      · have hv' := liveC_sub F hv
        refine ⟨hv'.1, ?_⟩
        show v < 2 * hi - 1
        omega
      · show hi ≤ 2 * hi - 1
        omega
    | some y =>
      rw [hmin] at h
      have h' : splitB (searchF K K' m0 Ch f) (opens X) F (succProd X) X.prod hi b m l y (Nat.succ y) = true := h
      unfold splitB at h'
      obtain ⟨hin, hout⟩ := cond_ff h'
      obtain ⟨hyl, hymin⟩ := minF_some l y hmin
      obtain ⟨hloy, hyhi⟩ := hII y hyl
      have hyX : y ∉ X := fun hm => by
        have := hXlo y hm
        omega
      have hsy : St P d X y b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have := hymin p (hI p hp h1 (by omega) hpX)
        omega
      by_cases hy : y ∈ P
      · have hyp := (C.hP y hy).1
        have hy2 := (C.hP y hy).2
        have hXp : ∀ x ∈ X, x.Prime := fun x hx => (C.hP x (hs.1 x hx)).1
        have hX3 : ∀ x ∈ X, x ≠ 3 := fun x hx e => C.hY0 3 (by decide) (e ▸ hs.1 x hx)
        have hOc : opens (y :: X) = y :: keepO (y + 1) (opens X) :=
          opens_cons_keep hyp.two_le (fun x hx hd => by
            have hxlt := hXlo x hx
            have hxp := C.hP x (hs.1 x hx)
            have hle := Nat.le_of_dvd (Nat.succ_pos x) hd
            rcases hxp.1.eq_two_or_odd with h2 | h2
            · exact hxp.2 h2
            · rcases hyp.eq_two_or_odd with h3 | h3
              · exact hy2 h3
              · omega)
        have hs2 : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := st_incl hsy hy hyX
        have hF2 : Fcomp (famUpd y (closedG (y + 1) (opens X)) (3 ^ (b - v3F (y + 1) + 1)) F) (y :: X)
            (b - v3F (y + 1)) := fcomp_incl hF (Nat.sub_le b (v3F (y + 1))) hXp hX3 hOc hyp
        unfold inB2 inB3 at hin
        refine sound C Ch hCh f (y :: X) (y :: keepO (Nat.succ y) (opens X))
          (famUpd y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y))))) F)
          (Nat.mul (Nat.succ y) (succProd X)) (Nat.mul y X.prod) (Nat.succ y) (Nat.succ (Nat.mul 2 y))
          (Nat.sub b (v3F (Nat.succ y))) (Nat.add m (v2F (Nat.succ y)))
          (liveC (Nat.succ y)
            (famUpd y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y))))) F))
          ⟨hOc.symm, ?_, ?_, fun x hx => ?_, hF2, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hin hs2
        · unfold succProd
          rw [List.map_cons, List.prod_cons]
          rfl
        · rw [List.prod_cons]
          rfl
        · show x < y + 1
          rcases List.mem_cons.mp hx with h1 | h1
          · omega
          · have := hXlo x h1
            omega
        · have h1' : y + 1 ≤ p := h1
          have h2' : p < 2 * y + 1 := h2
          exact cand_mem C hs2 hF2 (by omega) hp h1' (by omega) hpX
        · have hv' := liveC_sub _ hv
          refine ⟨hv'.1, ?_⟩
          show v < 2 * y + 1
          have h3 : v + 1 < 2 * (y + 1) := hv'.2
          omega
        · show y + 1 ≤ 2 * y + 1
          omega
      · have hs3 : St P d X (y + 1) b m := st_mono hsy fun p hp h1 h2 => by
          have e : p = y := by omega
          rw [e] at hp
          exact absurd hp hy
        refine sound C Ch hCh f X (opens X) F (succProd X) X.prod (Nat.succ y) hi b m (remF y l)
          ⟨rfl, rfl, rfl, fun x hx => ?_, hF, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hout hs3
        · show x < y + 1
          have := hXlo x hx
          omega
        · have h1' : y + 1 ≤ p := h1
          exact mem_remF l (hI p hp (by omega) h2 hpX) (by omega)
        · obtain ⟨hvl, hvy⟩ := remF_sub l hv
          have h3 := hymin v hvl
          have h4 := (hII v hvl).2
          refine ⟨?_, h4⟩
          show y + 1 ≤ v
          omega
        · show y + 1 ≤ hi
          omega

/-- The evaluation of one chunk: the search from the state `s`, with the oracle `Ch`. -/
noncomputable def runF (K K' m0 fuel : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  searchF K K' m0 Ch fuel s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.1 s.2.1 s.2.2.1
    s.2.2.2.1 s.2.2.2.2.2.2.2.2

theorem dead_of_run {d K K' m0 fuel : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s)
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) (h : runF K K' m0 fuel Ch s = true) : Dead P d s :=
  fun X hL hs => sound C Ch hCh fuel X _ _ _ _ _ _ _ _ _ hL h hs


/-- A successful root certificate excludes every finite support satisfying this fixed window. -/
theorem no_support_of_root {K K' m0 b fuel : ℕ} {P : Finset ℕ}
    (C : Ctx P (∑ p ∈ P, (p + 1).factorization 2) K K' m0)
    (hbudget : (∑ p ∈ P, (p + 1).factorization 3) ≤ b)
    (hrun : runF K K' m0 fuel [] (4, 7, b, 0, 1, 1, [], initialFamilies b, [5]) = true) : False := by
  classical
  have hSt : St P (∑ p ∈ P, (p + 1).factorization 2) [] 4 b 0 := by
    have hfil : P.filter (fun p => p ∉ ([] : List ℕ)) = P :=
      Finset.filter_true_of_mem fun p _ => List.not_mem_nil
    refine ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun p hp hp4 => ?_, ?_, ?_⟩
    · have hp2 := (C.hP p hp).2
      have hpmin := (C.hP p hp).1.two_le
      have hp3 := C.hY0 3 (by decide)
      have he : p = 3 := by omega
      exact absurd (he ▸ hp) hp3
    · simpa only [hfil] using hbudget
    · simp only [hfil, Nat.zero_add, le_refl]
  have hL : Link P [] [] (initialFamilies b) 1 1 4 7 b [5] := by
    refine ⟨rfl, rfl, rfl, fun _ hx => absurd hx List.not_mem_nil, fcomp_init b,
      fun p hp h1 h2 _ => ?_, fun v hv => ?_, by norm_num, by norm_num⟩
    · have hpp := (C.hP p hp).1
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact List.mem_cons_self
      · exact absurd hpp (by norm_num)
    · rw [List.mem_singleton] at hv
      omega
  exact dead_of_run C [] (by simp) _ hrun [] hL hSt

/-- A successful root certificate excludes every finite support satisfying this fixed window. -/
theorem no_support_of_dead {K K' m0 b : ℕ} {P : Finset ℕ}
    (C : Ctx P (∑ p ∈ P, (p + 1).factorization 2) K K' m0)
    (hbudget : (∑ p ∈ P, (p + 1).factorization 3) ≤ b)
    (hdead : Dead P (∑ p ∈ P, (p + 1).factorization 2) (4, 7, b, 0, 1, 1, [], initialFamilies b, [5])) : False := by
  classical
  have hSt : St P (∑ p ∈ P, (p + 1).factorization 2) [] 4 b 0 := by
    have hfil : P.filter (fun p => p ∉ ([] : List ℕ)) = P :=
      Finset.filter_true_of_mem fun p _ => List.not_mem_nil
    refine ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun p hp hp4 => ?_, ?_, ?_⟩
    · have hp2 := (C.hP p hp).2
      have hpmin := (C.hP p hp).1.two_le
      have hp3 := C.hY0 3 (by decide)
      have he : p = 3 := by omega
      exact absurd (he ▸ hp) hp3
    · simpa only [hfil] using hbudget
    · simp only [hfil, Nat.zero_add, le_refl]
  have hL : Link P [] [] (initialFamilies b) 1 1 4 7 b [5] := by
    refine ⟨rfl, rfl, rfl, fun _ hx => absurd hx List.not_mem_nil, fcomp_init b,
      fun p hp h1 h2 _ => ?_, fun v hv => ?_, by norm_num, by norm_num⟩
    · have hpp := (C.hP p hp).1
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact List.mem_cons_self
      · exact absurd hpp (by norm_num)
    · rw [List.mem_singleton] at hv
      omega
  exact hdead [] hL hSt

end ResidualFrontier
