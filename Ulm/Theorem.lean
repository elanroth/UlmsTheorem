/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Ulm.Classification
import Ulm.Invariance

/-!
# Ulm's theorem

**Ulm's theorem**: two countable reduced abelian `p`-groups `G` and `H` are isomorphic if
and only if they have the same Ulm invariants, `f_α(G) = f_α(H)` for every ordinal `α`,
where `f_α(G) = dim_{ℤ/p} (P_α / P_{α+1})` and `P_α = G[p] ∩ p^α G`.

## Main statements

* `ulm_theorem`: the biconditional.
* `ulm_invariants_of_iso`: isomorphic groups have the same Ulm invariants (any abelian
  groups; neither countability nor reducedness is needed).
* `iso_of_ulm_invariants`: countable reduced abelian `p`-groups with the same Ulm invariants
  are isomorphic.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954, Theorem 14.
* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11.
-/

open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Ulm's theorem, easy direction.** Isomorphic abelian groups have the same Ulm
invariants at every ordinal. -/
theorem ulm_invariants_of_iso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (hiso : Nonempty (G ≃+ H)) :
    ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H) := by
  rcases hiso with ⟨φ⟩
  exact ulmInvariant_iso_invariant (p := p) φ

/-- **Ulm's theorem, hard direction.** Countable reduced abelian `p`-groups with the same
Ulm invariants at every ordinal are isomorphic. -/
theorem iso_of_ulm_invariants {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H)
    (hinv : ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H)) :
    Nonempty (G ≃+ H) :=
  iso_of_ulmInvariant_eq (p := p) hGred hHred hinv

/-- **Ulm's theorem** (Kaplansky, *Infinite Abelian Groups*, Theorem 14). Two countable
reduced abelian `p`-groups are isomorphic if and only if their Ulm invariants
`f_α = dim_{ℤ/p} (P_α / P_{α+1})` agree at every ordinal `α`. -/
theorem ulm_theorem {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H) :
    Nonempty (G ≃+ H) ↔
    ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H) :=
  ⟨ulm_invariants_of_iso p, iso_of_ulm_invariants p hGred hHred⟩
