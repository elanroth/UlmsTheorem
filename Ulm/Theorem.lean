import Ulm.Classification
import Ulm.Invariance

/-!
# Ulm's theorem

Ulm's theorem for countable reduced abelian `p`-groups (`ulm_theorem`) and its two
directions, `ulm_invariants_of_iso` and `iso_of_ulm_invariants`.
-/

open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

/-- Public easy direction of Ulm's theorem: an isomorphism preserves all
classical Ulm invariants. -/
theorem ulm_invariants_of_iso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (hiso : Nonempty (G ≃+ H)) :
    ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H) := by
  rcases hiso with ⟨φ⟩
  intro α
  exact ulmInvariant_iso_invariant (p := p) φ α

/-- Public hard direction of Ulm's theorem: equal classical Ulm invariants imply isomorphism
for countable reduced abelian `p`-groups. -/
theorem iso_of_ulm_invariants {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H)
    (hinv : ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H)) :
    Nonempty (G ≃+ H) := by
  exact iso_of_ulmInvariant_eq (p := p) hGred hHred hinv

/-- Ulm's theorem: two countable reduced abelian p-groups are isomorphic iff
their classical Ulm invariants agree. -/
theorem ulm_theorem {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    [Countable G] [Countable H]
    (hGred : IsReducedPGroup p G) (hHred : IsReducedPGroup p H) :
    Nonempty (G ≃+ H) ↔
    ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H) := by
  constructor
  · exact ulm_invariants_of_iso (p := p)
  · exact iso_of_ulm_invariants (p := p) hGred hHred
