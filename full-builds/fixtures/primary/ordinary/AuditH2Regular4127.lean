import H2Regular4127
open Finset
example : K4Compatible.Invalid ([151, 1951, 4127].foldl PaletteClosed.push (K4PrefixStates.rootAt 285)) := H2Regular4127.invalid
example {p : ℕ} {T : Finset ℕ} (hp : p.Prime) (large : 400 < p) (h3 : p % 3 = 2)
    (far : 2^128 < p) (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (balance : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r))
    (fixed : T.filter (· ≤ 4127) = {5,11,19,23,31,43,47,61,127,151,1951,4127}) : False :=
  H2Regular4127.original p hp large h3 far T allowed balance fixed
#print axioms H2Regular4127.invalid
#print axioms H2Regular4127.original
