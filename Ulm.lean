/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Ulm.Classification
import Ulm.Extension
import Ulm.Invariance
import Ulm.PGroups.Heights
import Ulm.PGroups.Socle
import Ulm.PGroups.Subgroups
import Ulm.PGroups.UlmInvariants
import Ulm.PGroups.UlmSubgroups
import Ulm.Pure
import Ulm.Theorem

/-!
# Ulm's theorem for countable reduced abelian `p`-groups

This library proves **Ulm's theorem**: two countable reduced abelian `p`-groups are
isomorphic if and only if they have the same Ulm invariants at every ordinal.

```
theorem ulm_theorem {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H) :
    Nonempty (G ≃+ H) ↔
      ∀ α : Ordinal.{0}, ulmInvariant p α (G := G) = ulmInvariant p α (G := H)
```

The proof is Kaplansky's: a back-and-forth construction over finite height-preserving
partial isomorphisms, whose forth step is Kaplansky's extension lemma.

## Map of the library

* `Ulm.PGroups.Subgroups`: the subgroups `p^n G` (`pPow`) and `p H` (`pImage`).
* `Ulm.PGroups.UlmSubgroups`: the Ulm filtration `p^α G` (`ulmSubgroup`), by transfinite
  recursion, and its basic properties.
* `Ulm.PGroups.Heights`: primary, reduced and separable groups (`IsReducedPGroup` is the
  hypothesis of the theorem), and the finite `p`-height `pHeight`.
* `Ulm.PGroups.Socle`: the socle `G[p]` (`pSocle`) and `P_α = G[p] ∩ p^α G`
  (`pSocleAt`), as vector spaces over `ℤ/p`.
* `Ulm.PGroups.UlmInvariants`: the Ulm invariants `ulmInvariant`, the Ulm length
  `ulmLength`, and the invariants relative to a subgroup (Hill, marked-graded, overhang).
* `Ulm.Invariance`: isomorphic groups have the same Ulm invariants
  (`ulmInvariant_iso_invariant`).
* `Ulm.Pure`: the ordinal height `ulmHeight`, proper elements (`IsProper`),
  height-preserving maps, the `p`-order, pure and isotype subgroups.
* `Ulm.Extension`: Kaplansky's extension lemma (`kaplansky_extend`): a finite
  height-preserving partial isomorphism `G ⇀ H` between groups with the same Ulm invariants
  extends to cover any given element of `G`.
* `Ulm.Classification`: the back-and-forth construction and the hard direction
  (`iso_of_ulmInvariant_eq`).
* `Ulm.Theorem`: `ulm_theorem` and its two directions, `ulm_invariants_of_iso` and
  `iso_of_ulm_invariants`.

## Notation

Groups are additive, so `p x` is written `p • x` and `p^n x` is `p ^ n • x`.

* `p^α G` (also `G_α`): the Ulm subgroup `ulmSubgroup p α`, with `p^0 G = G`,
  `p^(α+1) G = p (p^α G)` and `p^λ G = ⋂_{β<λ} p^β G` at limits.
* `G[p] = {x | p x = 0}`: the socle `pSocle p`.
* `P_α = G[p] ∩ p^α G`: the filtered socle `pSocleAt p α`.
* `f_α(G) = dim_{ℤ/p} (P_α / P_{α+1})`: the Ulm invariant `ulmInvariant p α`.
* `h(x)`: the height of `x`, the largest `α` with `x ∈ p^α G` (`ulmHeight p x`).

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954, Theorem 14.
* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11.
-/
