import Ulm.Classification
import Ulm.Extension
import Ulm.Invariance
import Ulm.PGroups.Heights
import Ulm.PGroups.Morphisms
import Ulm.PGroups.Socle
import Ulm.PGroups.Subgroups
import Ulm.PGroups.UlmInvariants
import Ulm.PGroups.UlmSubgroups
import Ulm.Pure
import Ulm.Theorem

/-!
# Ulm's theorem for countable reduced abelian p-groups

## Scope

We formalize **Ulm's theorem**: two countable reduced abelian p-groups are
isomorphic iff their Ulm invariants agree at every ordinal.

The supporting layer — the transfinite Ulm filtration `p^α G`, the socle,
heights, purity, and Kaplansky's extension lemma — lives in `Ulm/PGroups/` and
`Ulm/`, and is reusable independently of the theorem.

## Notation

Throughout we work with additive abelian groups.
- `p ^ n • x` : the n-fold p-multiple of x (standard Mathlib nsmul)
- `pPow p n G` : Ulm subgroup p^n · G ⊆ G  (ℕ-indexed)
- `ulmSubgroup p α G` : Ulm subgroup p^α · G ⊆ G  (Ordinal-indexed)
- `ulmInvariant p α G` : dim_{ℤ/pℤ} (P_α / P_{α+1}) where `P_α = G[p] ∩ p^α G`
- `ulmLength p G` : least α with p^α G = 0  (for reduced groups)
-/
