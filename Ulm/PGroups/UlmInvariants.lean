/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Ulm.PGroups.Socle

/-!
# Ulm invariants

For a prime `p`, an abelian group `G` and an ordinal `α`, let `P_α = G[p] ∩ p^α G`. The
**Ulm invariant** of `G` at `α` is
`f_α(G) = dim_{ℤ/p} (P_α / P_{α+1})`,
a cardinal. Ulm's theorem says that these cardinals, over all `α`, determine a countable
reduced abelian `p`-group up to isomorphism.

The file also defines the invariants of a group relative to a subgroup `S ≤ G` that the
extension argument and the back-and-forth analysis use: the Hill invariant
`P_α / (P_α ∩ (S + p^(α+1) G))`, the marked-graded space `P_α / (P_{α+1} + (S ∩ P_α))`,
and the overhang, which measures the difference between the two.

## Main definitions

* `ulmQuotient p α`: the quotient `P_α / P_{α+1}`, a vector space over `ℤ/p`.
* `ulmInvariant p α`: the Ulm invariant `f_α(G) = dim_{ℤ/p} (P_α / P_{α+1})`.
* `ulmLength p hred`: the least `α` with `p^α G = 0`, for a reduced `p`-group `G`.
* `hillInvariant p S α`: the Hill invariant of `G` relative to `S`, also called the
  relative Ulm invariant (`relativeUlmInvariant`).
* `markedGradedInvariant p S α`: the dimension of `P_α / (P_{α+1} + (S ∩ P_α))`.
* `overhangInvariant p S α`: the dimension of the kernel of the natural surjection from the
  marked-graded space onto the Hill space.
* `layerQuotient p α`, `layerInvariant p α`: the quotient `p^α G / p^(α+1) G` and its
  dimension. These are auxiliary; they are not the Ulm invariants.

## Main statements

* `ulmLength.inv_zero_of_ge`: the Ulm invariants vanish from the Ulm length on.
* `hillInvariant_bot`, `markedGradedInvariant_bot`: relative to `S = 0`, both relative
  invariants are the Ulm invariant.
* `relativeUlmInvariant_add_occupiedInvariant`: the Hill invariant plus the dimension of
  the part of `P_α / P_{α+1}` occupied by `S` is the Ulm invariant.
* `hillInvariant_add_overhangInvariant`: the Hill invariant plus the overhang is the
  marked-graded invariant.

## References

* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11, Section 1.
* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954, Theorem 14.
* K. Benabdallah, B. Charles, A. Mader, for the overhang at finite levels.
-/

open Ordinal Cardinal

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The filtration quotient `p^α G / p^(α+1) G` -/

/-- The inclusion `p^(α+1) G → p^α G`. -/
noncomputable def layerSuccIncl {G : Type*} [AddCommGroup G] (α : Ordinal) :
    ulmSubgroup p (Order.succ α) (G := G) →+ ulmSubgroup p α (G := G) := by
  refine AddSubgroup.subtype _ |>.codRestrict _ ?_
  intro x
  exact ulmSubgroup_antitone p (Order.le_succ α) x.property

/-- The quotient `p^α G / p^(α+1) G`. Its dimension is not the Ulm invariant: the Ulm
invariant uses only the socle, `P_α / P_{α+1}`. -/
noncomputable def layerQuotient {G : Type*} [AddCommGroup G] (α : Ordinal) :
    Type _ :=
  (ulmSubgroup p α (G := G)) ⧸
    ((ulmSubgroup p (Order.succ α) (G := G)).comap
      (ulmSubgroup p α (G := G)).subtype)

noncomputable instance {G : Type*} [AddCommGroup G] (α : Ordinal) :
    AddCommGroup (layerQuotient p α (G := G)) := by
  unfold layerQuotient
  infer_instance

omit hp in
/-- Every element of `p^α G / p^(α+1) G` is killed by `p`. -/
lemma layerQuotient_orderOf_dvd_p {G : Type*} [AddCommGroup G] (α : Ordinal)
    (x : layerQuotient p α (G := G)) : p • x = 0 :=
  Quotient.inductionOn x fun a ↦ (QuotientAddGroup.eq_zero_iff (p • a)).2 <|
    (mem_ulmSubgroup_succ_iff p α _).2 ⟨a, a.2, rfl⟩

/-- `p^α G / p^(α+1) G` is a vector space over `ℤ/p`. -/
noncomputable instance layerQuotient_module {G : Type*} [AddCommGroup G]
    (α : Ordinal) : Module (ZMod p) (layerQuotient p α (G := G)) := by
  classical
  refine AddCommGroup.zmodModule (n := p) (G := layerQuotient p α (G := G)) ?_
  intro x
  simpa using layerQuotient_orderOf_dvd_p p α x

/-- The dimension `dim_{ℤ/p} (p^α G / p^(α+1) G)`. -/
noncomputable def layerInvariant {G : Type*} [AddCommGroup G]
    (α : Ordinal) : Cardinal :=
  Module.rank (ZMod p) (layerQuotient p α (G := G))

/-! ### The Ulm quotient `P_α / P_{α+1}` -/

/-- `P_{α+1}` as a `ℤ/p`-subspace of `P_α`. -/
noncomputable def ulmDenSubmodule {G : Type*} [AddCommGroup G] (α : Ordinal) :
    Submodule (ZMod p) (pSocleAt p α (G := G)) :=
  AddSubgroup.toZModSubmodule p (pSocleAt_succ_subgroupOf p α)

/-- The Ulm quotient `P_α / P_{α+1}` at `α`, where `P_α = G[p] ∩ p^α G`. -/
abbrev ulmQuotient {G : Type*} [AddCommGroup G] (α : Ordinal) :
    Type _ :=
  (pSocleAt p α (G := G)) ⧸ ulmDenSubmodule p α

/-- Every element of the Ulm quotient `P_α / P_{α+1}` is killed by `p`. -/
lemma ulmQuotient_orderOf_dvd_p {G : Type*} [AddCommGroup G] (α : Ordinal)
    (x : ulmQuotient p α (G := G)) : p • x = 0 := by
  refine Quotient.inductionOn x ?_
  intro a
  have hp0 : p • a = 0 := by
    ext
    simpa using (mem_pSocleAt p α (a : G)).1 a.property |>.1
  change (Submodule.Quotient.mk (p • a) : ulmQuotient p α (G := G)) = 0
  rw [hp0]
  rfl

/-- The **Ulm invariant** `f_α(G) = dim_{ℤ/p} (P_α / P_{α+1})`, where
`P_α = G[p] ∩ p^α G`. It is a cardinal; it is `0` from the Ulm length of `G` on. -/
noncomputable def ulmInvariant {G : Type*} [AddCommGroup G]
    (α : Ordinal) : Cardinal :=
  Module.rank (ZMod p) (ulmQuotient p α (G := G))

/-! ### Invariants relative to a subgroup: Hill, marked-graded, overhang -/

section RelativeInvariants

variable {G : Type*} [AddCommGroup G]

/-- The subgroup `P_{α+1} + (S ∩ P_α)` of `P_α`, for a subgroup `S ≤ G`. -/
noncomputable def markedGradedDen (S : AddSubgroup G) (α : Ordinal) :
    AddSubgroup (pSocleAt p α (G := G)) :=
  (pSocleAt p (Order.succ α) ⊔ (S ⊓ pSocleAt p α)).comap
    (pSocleAt p α).subtype

/-- `P_{α+1} + (S ∩ P_α)` as a `ℤ/p`-subspace of `P_α`. -/
noncomputable def markedGradedSubmodule (S : AddSubgroup G) (α : Ordinal) :
    Submodule (ZMod p) (pSocleAt p α (G := G)) :=
  AddSubgroup.toZModSubmodule p (markedGradedDen p S α)

/-- The marked-graded space `P_α / (P_{α+1} + (S ∩ P_α))`: the part of the Ulm quotient
`P_α / P_{α+1}` not spanned by elements of `S`. -/
abbrev markedGradedQuotient (S : AddSubgroup G) (α : Ordinal) : Type _ :=
  (pSocleAt p α (G := G)) ⧸ markedGradedSubmodule p S α

/-- The marked-graded invariant `dim_{ℤ/p} (P_α / (P_{α+1} + (S ∩ P_α)))`. -/
noncomputable def markedGradedInvariant (S : AddSubgroup G) (α : Ordinal) : Cardinal :=
  Module.rank (ZMod p) (markedGradedQuotient p S α)

/-- Relative to `S = 0`, the marked-graded invariant is the Ulm invariant. -/
theorem markedGradedInvariant_bot (α : Ordinal) :
    markedGradedInvariant p (⊥ : AddSubgroup G) α = ulmInvariant p α (G := G) := by
  have hden :
      markedGradedSubmodule p (⊥ : AddSubgroup G) α = ulmDenSubmodule p α := by
    ext x
    simp [markedGradedSubmodule, markedGradedDen, ulmDenSubmodule,
      pSocleAt_succ_subgroupOf]
  unfold markedGradedInvariant ulmInvariant
  change Module.rank (ZMod p)
      ((pSocleAt p α (G := G)) ⧸ markedGradedSubmodule p (⊥ : AddSubgroup G) α) =
    Module.rank (ZMod p)
      ((pSocleAt p α (G := G)) ⧸ ulmDenSubmodule p α)
  rw [hden]

/-- The subgroup `P_α ∩ (S + p^(α+1) G)` of `P_α`, for a subgroup `S ≤ G`. -/
noncomputable def hillDen (S : AddSubgroup G) (α : Ordinal) :
    AddSubgroup (pSocleAt p α (G := G)) :=
  (pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α))).comap
    (pSocleAt p α).subtype

/-- `P_α ∩ (S + p^(α+1) G)` as a `ℤ/p`-subspace of `P_α`. -/
noncomputable def hillSubmodule (S : AddSubgroup G) (α : Ordinal) :
    Submodule (ZMod p) (pSocleAt p α (G := G)) :=
  AddSubgroup.toZModSubmodule p (hillDen p S α)

/-- The Hill space `P_α / (P_α ∩ (S + p^(α+1) G))` of `G` relative to `S`, also called the
relative Ulm space (Fuchs, Chapter 11). -/
abbrev hillQuotient (S : AddSubgroup G) (α : Ordinal) : Type _ :=
  (pSocleAt p α (G := G)) ⧸ hillSubmodule p S α

/-- The **Hill invariant** `f_α(G, S) = dim_{ℤ/p} (P_α / (P_α ∩ (S + p^(α+1) G)))`. A nonzero
class is represented by an element of order `p` and height exactly `α` that is proper with
respect to `S` (see `relativeUlmQuotient_nontrivial_iff_proper`). -/
noncomputable def hillInvariant (S : AddSubgroup G) (α : Ordinal) : Cardinal :=
  Module.rank (ZMod p) (hillQuotient p S α)

/-- Relative to `S = 0`, the Hill invariant is the Ulm invariant. -/
theorem hillInvariant_bot (α : Ordinal) :
    hillInvariant p (⊥ : AddSubgroup G) α = ulmInvariant p α (G := G) := by
  have hden :
      hillSubmodule p (⊥ : AddSubgroup G) α = ulmDenSubmodule p α := by
    ext x
    simp [hillSubmodule, hillDen, ulmDenSubmodule, pSocleAt_succ_subgroupOf,
      AddSubgroup.mem_addSubgroupOf, ((mem_pSocleAt p α (x : G)).1 x.property).1]
  unfold hillInvariant ulmInvariant
  change Module.rank (ZMod p)
      ((pSocleAt p α (G := G)) ⧸ hillSubmodule p (⊥ : AddSubgroup G) α) =
    Module.rank (ZMod p)
      ((pSocleAt p α (G := G)) ⧸ ulmDenSubmodule p α)
  rw [hden]

/-- Another name for `hillDen`, in relative-Ulm terminology. -/
noncomputable abbrev relativeUlmDen (S : AddSubgroup G) (α : Ordinal) :=
  hillDen p S α

/-- Another name for `hillSubmodule`, in relative-Ulm terminology. -/
noncomputable abbrev relativeUlmSubmodule (S : AddSubgroup G) (α : Ordinal) :=
  hillSubmodule p S α

/-- Another name for `hillQuotient`, the relative Ulm space. -/
abbrev relativeUlmQuotient (S : AddSubgroup G) (α : Ordinal) :=
  hillQuotient p S α

/-- Another name for `hillInvariant`, the relative Ulm invariant. -/
noncomputable abbrev relativeUlmInvariant (S : AddSubgroup G) (α : Ordinal) :=
  hillInvariant p S α

/-- `P_{α+1} + (S ∩ P_α) ≤ P_α ∩ (S + p^(α+1) G)`, so the marked-graded space maps onto
the Hill space. -/
lemma markedGradedSubmodule_le_hillSubmodule (S : AddSubgroup G) (α : Ordinal) :
    markedGradedSubmodule p S α ≤ hillSubmodule p S α := by
  intro x hx
  change (x : G) ∈ pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α))
  change (x : G) ∈ pSocleAt p (Order.succ α) ⊔ (S ⊓ pSocleAt p α) at hx
  have hle : pSocleAt p (Order.succ α) ⊔ (S ⊓ pSocleAt p α) ≤
      S ⊔ ulmSubgroup p (Order.succ α) :=
    sup_le (fun _ hy ↦ AddSubgroup.mem_sup_right hy.2) (fun _ hy ↦ AddSubgroup.mem_sup_left hy.1)
  exact ⟨x.property, hle hx⟩

/-- `P_{α+1} ≤ P_α ∩ (S + p^(α+1) G)`, so the Ulm quotient maps onto the Hill space. -/
lemma ulmDenSubmodule_le_hillSubmodule (S : AddSubgroup G) (α : Ordinal) :
    ulmDenSubmodule p α ≤ hillSubmodule p S α := by
  intro x hx
  change (x : G) ∈ pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α))
  change (x : G) ∈ pSocleAt p (Order.succ α) at hx
  exact ⟨x.property, AddSubgroup.mem_sup_right hx.2⟩

/-- The subspace `(P_α ∩ (S + p^(α+1) G)) / P_{α+1}` of the Ulm quotient `P_α / P_{α+1}`:
the part of the Ulm quotient occupied by `S`. -/
noncomputable def relativeOccupiedSubmodule (S : AddSubgroup G) (α : Ordinal) :
    Submodule (ZMod p) (ulmQuotient p α (G := G)) :=
  (hillSubmodule p S α).map (ulmDenSubmodule p α).mkQ

/-- The Ulm quotient modulo the subspace occupied by `S` is the Hill space. -/
noncomputable def occupiedQuotientEquivRelative (S : AddSubgroup G) (α : Ordinal) :
    (ulmQuotient p α (G := G) ⧸ relativeOccupiedSubmodule p S α) ≃ₗ[ZMod p]
      hillQuotient p S α :=
  Submodule.quotientQuotientEquivQuotient
    (ulmDenSubmodule p α) (hillSubmodule p S α)
    (ulmDenSubmodule_le_hillSubmodule p S α)

/-- The Ulm invariant splits as the Hill invariant plus the dimension of the subspace
occupied by `S`: `f_α(G) = f_α(G, S) + dim ((P_α ∩ (S + p^(α+1) G)) / P_{α+1})`. -/
theorem relativeUlmInvariant_add_occupiedInvariant
    (S : AddSubgroup G) (α : Ordinal) :
    relativeUlmInvariant p S α +
        Module.rank (ZMod p) (relativeOccupiedSubmodule p S α) =
      ulmInvariant p α (G := G) := by
  unfold relativeUlmInvariant hillInvariant ulmInvariant
  rw [← (occupiedQuotientEquivRelative p S α).rank_eq]
  exact Submodule.rank_quotient_add_rank (relativeOccupiedSubmodule p S α)

/-- The overhang: the kernel of the natural surjection from the marked-graded space
`P_α / (P_{α+1} + (S ∩ P_α))` onto the Hill space. Benabdallah, Charles and Mader use it at
finite levels; here it is defined at every ordinal. -/
noncomputable def overhangSubmodule (S : AddSubgroup G) (α : Ordinal) :
    Submodule (ZMod p) (markedGradedQuotient p S α) :=
  (hillSubmodule p S α).map (markedGradedSubmodule p S α).mkQ

/-- The dimension of the overhang. -/
noncomputable def overhangInvariant (S : AddSubgroup G) (α : Ordinal) : Cardinal :=
  Module.rank (ZMod p) (overhangSubmodule (p := p) S α)

/-- The natural map from the marked-graded space onto the Hill space. -/
noncomputable def markedGradedToHill (S : AddSubgroup G) (α : Ordinal) :
    markedGradedQuotient p S α →ₗ[ZMod p] hillQuotient p S α :=
  Submodule.factor (markedGradedSubmodule_le_hillSubmodule p S α)

/-- The natural map from the marked-graded space to the Hill space is onto. -/
theorem markedGradedToHill_surjective (S : AddSubgroup G) (α : Ordinal) :
    Function.Surjective (markedGradedToHill (p := p) S α) :=
  Submodule.factor_surjective (markedGradedSubmodule_le_hillSubmodule p S α)

/-- The marked-graded invariant is the Hill invariant plus the overhang, from the exact
sequence `0 → overhang → marked-graded space → Hill space → 0`. -/
theorem hillInvariant_add_overhangInvariant
    (S : AddSubgroup G) (α : Ordinal) :
    hillInvariant p S α + overhangInvariant (p := p) S α =
      markedGradedInvariant p S α := by
  unfold hillInvariant overhangInvariant markedGradedInvariant
  unfold hillQuotient markedGradedQuotient overhangSubmodule
  rw [← (Submodule.quotientQuotientEquivQuotient
    (markedGradedSubmodule p S α) (hillSubmodule p S α)
    (markedGradedSubmodule_le_hillSubmodule p S α)).rank_eq]
  exact Submodule.rank_quotient_add_rank (overhangSubmodule p S α)

/-- `hillInvariant_add_overhangInvariant`, stated with `relativeUlmInvariant`. -/
theorem relativeUlmInvariant_add_overhangInvariant
    (S : AddSubgroup G) (α : Ordinal) :
    relativeUlmInvariant p S α + overhangInvariant (p := p) S α =
      markedGradedInvariant p S α :=
  hillInvariant_add_overhangInvariant p S α

end RelativeInvariants

/-! ### Ulm length -/

/-- The **Ulm length** of a reduced `p`-group `G`: the least ordinal `α` with `p^α G = 0`.
For a countable reduced `p`-group it is a countable ordinal. -/
noncomputable def ulmLength {G : Type*} [AddCommGroup G] (_hred : IsReducedPGroup p G) :
    Ordinal.{0} :=
  sInf {α : Ordinal.{0} | ulmSubgroup p α (G := G) = ⊥}

namespace ulmLength

variable {G : Type*} [AddCommGroup G] (hred : IsReducedPGroup p G)

omit hp in
/-- In a reduced `p`-group, `p^α G = 0` for some `α`. -/
lemma exists_zero (hred' : IsReducedPGroup p G) :
    ∃ α : Ordinal.{0}, ulmSubgroup p α (G := G) = ⊥ :=
  hred'.reduced

omit hp in
/-- `p^λ G = 0`, where `λ` is the Ulm length. -/
lemma at_ulmLength : ulmSubgroup p (ulmLength p hred) (G := G) = ⊥ :=
  csInf_mem (exists_zero (p := p) (G := G) hred)

/-- The Ulm invariants vanish from the Ulm length on: `f_α(G) = 0` for `α ≥ λ`. -/
lemma inv_zero_of_ge (α : Ordinal) (hα : ulmLength p hred ≤ α) :
    ulmInvariant p α (G := G) = 0 := by
  have hzero : ulmSubgroup p α (G := G) = ⊥ :=
    le_bot_iff.mp ((ulmSubgroup_antitone p hα).trans (at_ulmLength p hred).le)
  have : Subsingleton (pSocleAt p α (G := G)) := by
    rw [pSocleAt, hzero, inf_bot_eq]
    infer_instance
  exact rank_subsingleton' (ZMod p) (ulmQuotient p α (G := G))

end ulmLength

/-! ### The last `n` Ulm invariants -/

/-- The `n` Ulm invariants `f_{ω·γ}(G), f_{ω·γ+1}(G), …, f_{ω·γ+n-1}(G)`. For a group of
Ulm length `ω·γ + n` these are its last `n` invariants. -/
noncomputable def tailInvariants {G : Type*} [AddCommGroup G]
    (γ : Ordinal) (n : ℕ) : Fin n → Cardinal :=
  fun k ↦ ulmInvariant p (ω * γ + k.1) (G := G)
