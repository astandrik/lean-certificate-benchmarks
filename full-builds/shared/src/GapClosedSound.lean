import GapClosed
import GapPruneProof
import K4PrefixStates

/-! Перевод числового сертификата в утверждение о настоящем остаточном множестве. -/

namespace GapClosed

open Finset Erdos1052Fast

theorem impossible {U : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState} {keep : ℕ → Bool}
    (C : Problem U K H D) (hkeep : PaletteGeneric.PrimeFilter keep)
    (done : Closed keep K H D s) : Impossible U (PaletteOnlyBridge.view s) := by
  induction done with
  | node s margin _ ih =>
    intro X hx
    obtain ⟨y,hy,least,child⟩ := Erdos1052FirstEdge.step C hx (Nat.pos_of_ne_zero margin) hkeep
    exact ih y child (insert y X) (push_represents C.forest hx hy least)

theorem root264_minimum {U X : Finset ℕ}
    (C : Problem U 6561 4096 PaletteTiles.D)
    (rep : Represents U X (PaletteOnlyBridge.view (K4PrefixStates.rootAt 264))) :
    ∃ y ∈ U \ X, (∀ r ∈ U \ X, y ≤ r) ∧ y ∉ ([4643, 4967, 5503] : List ℕ) := by
  let s := K4PrefixStates.rootAt 264
  have hm : 0 < PaletteClosed.margin 6561 4096 PaletteTiles.D s := by decide +kernel
  obtain ⟨y,hy,least,child⟩ := Erdos1052FirstEdge.step C rep hm PaletteOnlyBridge.keep_primes
  have test :
      (EarlyGapNumbers.children 6561 4096 PaletteTiles.D s).all
        (fun x ↦ decide (x ∉ ([4643, 4967, 5503] : List ℕ))) = true := by decide +kernel
  exact ⟨y,hy,least,of_decide_eq_true (List.all_eq_true.mp test y child)⟩

end GapClosed

#print axioms GapClosed.impossible
#print axioms GapClosed.root264_minimum
