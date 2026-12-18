# Ulm's theorem in Lean 4

A Lean 4 / Mathlib formalization of **Ulm's theorem**: two countable reduced abelian
`p`-groups are isomorphic if and only if they have the same Ulm invariants.

## The theorem

Fix a prime `p` and an abelian `p`-group `G`.

- `p^α G` is defined for every ordinal `α` by `p^0 G = G`, `p^(α+1) G = p (p^α G)`, and
  `p^λ G = ⋂_{β<λ} p^β G` at limits. `G` is **reduced** if it has no nonzero divisible
  subgroup; for a `p`-group this means `p^α G = 0` for some `α`.
- Let `G[p] = {x : p x = 0}` and `P_α = G[p] ∩ p^α G`. The **`α`-th Ulm invariant** of `G`
  is `f_G(α) = dim_{ℤ/p} (P_α / P_{α+1})`, a cardinal.

> **Theorem (Ulm).** Two countable reduced abelian `p`-groups `G` and `H` are isomorphic
> if and only if `f_G(α) = f_H(α)` for every ordinal `α`.

In Lean ([`Ulm/Theorem.lean`](Ulm/Theorem.lean)):

```lean
theorem ulm_theorem (p : ℕ) [Fact p.Prime] {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H) :
    Nonempty (G ≃+ H) ↔
      ∀ α : Ordinal.{0}, ulmInvariant p α (G := G) = ulmInvariant p α (G := H)
```

The two directions are also available separately as `ulm_invariants_of_iso` and
`iso_of_ulm_invariants`. The proof of the hard direction follows Kaplansky: an extension
lemma for height-preserving isomorphisms between finite subgroups, then a back-and-forth
construction over enumerations of `G` and `H`.

The definitions a reader should check are short:

| Lean name | Meaning | File |
|---|---|---|
| `IsReducedPGroup p G` | every element has order a power of `p`, and `p^α G = 0` for some `α` | [`Ulm/PGroups/Heights.lean`](Ulm/PGroups/Heights.lean) |
| `ulmSubgroup p α` | `p^α G` | [`Ulm/PGroups/UlmSubgroups.lean`](Ulm/PGroups/UlmSubgroups.lean) |
| `pSocleAt p α` | `P_α = G[p] ∩ p^α G` | [`Ulm/PGroups/Socle.lean`](Ulm/PGroups/Socle.lean) |
| `ulmInvariant p α` | `Module.rank (ZMod p) (P_α ⧸ P_{α+1})` | [`Ulm/PGroups/UlmInvariants.lean`](Ulm/PGroups/UlmInvariants.lean) |

## Comparison with the classical statement

> **Theorem 14.** *Two reduced countable primary abelian groups are isomorphic if and
> only if they have the same Ulm invariants.*
> (Kaplansky, *Infinite Abelian Groups*, p. 27)

Kaplansky defines the invariant on the same page as the dimension of `P_α / P_{α+1}` over
`ℤ/p`. Fuchs states the theorem as Theorem 1.6 of *Abelian Groups* (2015), p. 346.

The Lean statement is a biconditional, its conclusion is an isomorphism `G ≃+ H`, and the
invariants are compared at every ordinal, not only at finite levels. The hypothesis
`[Countable]` is needed: without it the theorem is false, with counterexamples of
cardinality `ℵ₁` (Fuchs, *Abelian Groups*, 1960, §39).

## Verifying

1. Install Lean with [elan](https://github.com/leanprover/elan). The version is pinned in
   `lean-toolchain`.
2. `lake exe cache get` downloads prebuilt Mathlib.
3. `lake build` builds the library and the tests.

The build fails if any proof is incomplete. [`UlmTest/AxiomGate.lean`](UlmTest/AxiomGate.lean)
records the axioms that `ulm_theorem` and its two directions depend on, and the build
checks them against the expected list:

```
'ulm_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. An unfinished proof would add `sorryAx` to the
list and the build would stop.

[`UlmTest/UlmDifferentialRegression.lean`](UlmTest/UlmDifferentialRegression.lean) guards
against a vacuous or mis-indexed invariant. It computes `f(0)` for `ℤ/4 ⊕ ℤ/4` and
`ℤ/2 ⊕ ℤ/8`, which have the same order, the same number of cyclic summands and the same
socle dimension, and deduces from the theorem that they are not isomorphic. (For a finite
direct sum of cyclic groups, `f(n)` is the number of summands of order `p^(n+1)`.)

## Layout

| Path | Contents |
|---|---|
| [`Ulm/PGroups/`](Ulm/PGroups) | `p`-height, the filtration `p^α G`, the socle, Ulm invariants |
| [`Ulm/`](Ulm) | invariance under isomorphism, proper elements, Kaplansky's extension lemma, the back-and-forth construction, the theorem |
| [`UlmTest/`](UlmTest) | the axiom check and the non-vacuity test |

The library [RAPs](https://github.com/elanroth/RAPs) builds on this one.

## How this was made

The proofs were written with the help of AI coding assistants and then cleaned up for
release. Lean's kernel checks every proof; the statements and definitions above are the
part to read.

## Citing and licence

See [`CITATION.cff`](CITATION.cff). Released under the Apache 2.0 licence; see
[`LICENSE`](LICENSE).
