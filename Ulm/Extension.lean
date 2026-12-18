/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Ulm.Pure

/-!
# Kaplansky's extension lemma

Let `G` and `H` be abelian `p`-groups, write `G_α = p^α G` for the Ulm subgroups and
`P_α = G[p] ∩ G_α` for the filtered socle, and let `f_G(α) = dim_{ℤ/p} (P_α / P_{α+1})` be the
Ulm invariants. This file proves the extension step of Kaplansky's proof of Ulm's theorem: if `G`
is reduced and `f_G = f_H`, then every height-preserving isomorphism `e : A ≅ B` between finite
subgroups `A ≤ G` and `B ≤ H` extends, for any prescribed `g ∈ G`, to a height-preserving
isomorphism between finite subgroups whose domain contains `g`. Used alternately on `G` and `H`,
this is the step of the back-and-forth construction of an isomorphism `G ≅ H` between countable
reduced `p`-groups with the same Ulm invariants.

The argument follows Kaplansky. Adjoining `p^{n-1} g, …, p g, g` in turn reduces to the case
`p g ∈ A`. Replace `g` by a representative `x` of the coset `g + A` that is *proper* over `A`
(its height is maximal in the coset), chosen so that `p x` has maximal height among the proper
representatives; let `α` be the height of `x`. An image `w` of `x` must satisfy `p w = e (p x)`,
have height exactly `α`, and be proper over `B`.
* Case I, `p x ∉ G_{α+2}`: every root `w ∈ H_α` of `e (p x)` works.
* Case II, `p x ∈ G_{α+2}`: subtracting a root of `p x` in `G_{α+1}` gives an element of `P_α`
  of height exactly `α`, proper over `A`. For a finite subgroup `S`, Kaplansky's map
  `S_α^* / S_{α+1} → P_α / P_{α+1}` is injective, and it is onto exactly when no such element
  exists. The source spaces for `A` and `B` are isomorphic and finite-dimensional and
  `f_G(α) = f_H(α)`, so the map for `B` is not onto either, which produces the image `w`.

Finally `a + n x ↦ e a + n w` is a well-defined homomorphism on `A + ⟨x⟩`, and it preserves
heights because `x` and `w` have the same height and are proper.

## Main definitions

* `stageAt p S α`: `S_α = S ∩ G_α`.
* `kaplanskyStar p S α`: `S_α^* = {x ∈ S_α | p x ∈ G_{α+2}}`.
* `kaplanskyDomainQuotient p S α`: the `ℤ/p`-vector space `S_α^* / S_{α+1}`.
* `kaplanskyMap p S α`: Kaplansky's map `S_α^* / S_{α+1} → P_α / P_{α+1}`, sending the class of
  `x` to the class of `x - y`, where `y ∈ G_{α+1}` and `p y = p x`.
* `UlmStage p`: a height-preserving isomorphism between finite subgroups of `G` and `H`.
* `UlmStageAt p α`: an isomorphism between finite subgroups that preserves membership in `G_α`,
  `G_{α+1}` and `G_{α+2}`, which is all that the choice of an image at height `α` uses.
* `adjoinElem A g`: the subgroup `A + ⟨g⟩`.

## Main statements

* `kaplanskyMap_injective`, `kaplanskyMap_range`: Kaplansky's map is injective with range
  `((S + G_{α+1}) ∩ P_α) / P_{α+1}`.
* `kaplanskyMap_not_surjective_iff_proper`: the map is not onto iff some element of `P_α` of
  height exactly `α` is proper over `S`.
* `kaplansky_not_surjective_transfer`: across a stage, and when `f_G(α) = f_H(α)`, failure of
  surjectivity passes from the `G` side to the `H` side.
* `exists_kaplanskyNormalized`: every coset of a finite subgroup has a representative with
  Kaplansky's two normalizations.
* `exists_kaplanskyTarget_caseI`, `exists_kaplanskyTarget_caseII`: the choice of the image `w`.
* `proper_adjoin_rep_mem_iff`: the height calculation for `a + n x` and `e a + n w`.
* `kaplansky_extend_one`: the extension when `p g ∈ A`.
* `kaplansky_extend`: **Kaplansky's extension lemma**, for arbitrary `g`.

## Implementation notes

The stages are finite subgroups, not finitely generated pure subgroups: a finite pure subgroup
meets `G_ω` trivially, so stages of that kind could never cover a nonzero element of `G_ω`.
Properness (`IsProper`) and heights (`ulmHeight`, valued in `WithTop Ordinal`) are defined in
`Ulm.Pure`. The target constructions take an `UlmStageAt` rather than an `UlmStage` so that they
also apply to isomorphisms that preserve heights only below a cutoff ordinal.

## References

* I. Kaplansky, *Infinite Abelian Groups*, Theorem 14 (Ulm's theorem) and its proof.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]

/-! ## Kaplansky's map `S_α^* / S_{α+1} → P_α / P_{α+1}` -/

/-- `S_α = S ∩ G_α`, the elements of `S` of height at least `α`. -/
noncomputable def stageAt (S : AddSubgroup G) (α : Ordinal) : AddSubgroup G :=
  S ⊓ ulmSubgroup p α

/-- Kaplansky's subgroup `S_α^* = {x ∈ S_α | p x ∈ G_{α+2}}`: the elements of `S` of height at
least `α` whose `p`-multiple has height at least `α + 2`. -/
noncomputable def kaplanskyStar (S : AddSubgroup G) (α : Ordinal) : AddSubgroup G where
  carrier := {x | x ∈ S ∧ x ∈ ulmSubgroup p α ∧
    p • x ∈ ulmSubgroup p (Order.succ (Order.succ α))}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hxS, hxα, hpx⟩ ⟨hyS, hyα, hpy⟩
    exact ⟨S.add_mem hxS hyS, (ulmSubgroup p α).add_mem hxα hyα, by
      rw [smul_add]
      exact (ulmSubgroup p (Order.succ (Order.succ α))).add_mem hpx hpy⟩
  neg_mem' := by
    rintro x ⟨hxS, hxα, hpx⟩
    exact ⟨S.neg_mem hxS, (ulmSubgroup p α).neg_mem hxα, by
      rw [smul_neg]
      exact (ulmSubgroup p (Order.succ (Order.succ α))).neg_mem hpx⟩

omit hp in
/-- `S_{α+1} ≤ S_α^*`: if `x ∈ G_{α+1}` then `p x ∈ G_{α+2}`. -/
lemma stageAt_succ_le_kaplanskyStar (S : AddSubgroup G) (α : Ordinal) :
    stageAt p S (Order.succ α) ≤ kaplanskyStar p S α := by
  intro x hx
  refine ⟨hx.1, ulmSubgroup_antitone p (Order.le_succ α) hx.2, ?_⟩
  rw [ulmSubgroup_succ]
  exact ⟨x, hx.2, rfl⟩

/-- `S_{α+1}`, viewed as a subgroup of `S_α^*`. -/
noncomputable def stageAtSuccInStar (S : AddSubgroup G) (α : Ordinal) :
    AddSubgroup (kaplanskyStar p S α) :=
  (stageAt p S (Order.succ α)).comap (kaplanskyStar p S α).subtype

/-- The quotient `S_α^* / S_{α+1}`, the source of Kaplansky's map. It is killed by `p`, so it
is a vector space over `ℤ/p`. -/
noncomputable def kaplanskyDomainQuotient (S : AddSubgroup G) (α : Ordinal) : Type u :=
  kaplanskyStar p S α ⧸ stageAtSuccInStar p S α

/-- The group structure of the quotient `S_α^* / S_{α+1}`. -/
noncomputable instance (S : AddSubgroup G) (α : Ordinal) :
    AddCommGroup (kaplanskyDomainQuotient p S α) := by
  unfold kaplanskyDomainQuotient
  infer_instance

omit hp in
/-- `S_α^* / S_{α+1}` is killed by `p`: for `x ∈ S_α^*`, `p x ∈ S ∩ G_{α+2} ≤ S_{α+1}`. -/
lemma kaplanskyDomainQuotient_orderOf_dvd_p
    (S : AddSubgroup G) (α : Ordinal)
    (x : kaplanskyDomainQuotient p S α) :
    p • x = 0 := by
  refine Quotient.inductionOn x ?_
  intro a
  change QuotientAddGroup.mk' (stageAtSuccInStar p S α) (p • a) =
    QuotientAddGroup.mk' (stageAtSuccInStar p S α) 0
  apply (QuotientAddGroup.mk'_eq_mk' _).2
  refine ⟨-(p • a), ?_, by simp⟩
  change (-(p • (a : G))) ∈ stageAt p S (Order.succ α)
  refine ⟨S.neg_mem (S.nsmul_mem a.property.1 p), ?_⟩
  apply (ulmSubgroup p (Order.succ α)).neg_mem
  exact ulmSubgroup_antitone p (Order.le_succ (Order.succ α)) a.property.2.2

/-- `S_α^* / S_{α+1}` as a vector space over `ℤ/p`. -/
noncomputable instance kaplanskyDomainQuotient_module
    (S : AddSubgroup G) (α : Ordinal) :
    Module (ZMod p) (kaplanskyDomainQuotient p S α) := by
  classical
  refine AddCommGroup.zmodModule (n := p) (G := kaplanskyDomainQuotient p S α) ?_
  intro x
  exact kaplanskyDomainQuotient_orderOf_dvd_p p S α x

/-- An additive map `U : S_α^* / S_{α+1} → P_α / P_{α+1}`, viewed as a `ℤ/p`-linear map (both
groups are killed by `p`). -/
noncomputable def kaplanskyLinearMap
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) :
    kaplanskyDomainQuotient p S α →ₗ[ZMod p] ulmQuotient p α (G := G) :=
  U.toZModLinearMap p

/-- The part of the Ulm layer `P_α / P_{α+1}` occupied by a map `U` out of `S_α^* / S_{α+1}`:
the range of `U`. -/
noncomputable def kaplanskyOccupiedSubmodule
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) :
    Submodule (ZMod p) (ulmQuotient p α (G := G)) :=
  LinearMap.range (kaplanskyLinearMap p S α U)

/-- The room left in the Ulm layer by `U`: the quotient of `P_α / P_{α+1}` by the range of `U`.
It is trivial exactly when `U` is onto. -/
abbrev kaplanskyRoomQuotient
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) : Type _ :=
  ulmQuotient p α (G := G) ⧸ kaplanskyOccupiedSubmodule p S α U

/-- The dimension over `ℤ/p` of the room left in the Ulm layer by `U`. -/
noncomputable def kaplanskyRoomInvariant
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) :
    Cardinal :=
  Module.rank (ZMod p) (kaplanskyRoomQuotient p S α U)

/-- The dimension of the room left by `U` plus the dimension of the range of `U` is the Ulm
invariant `f_G(α)`. -/
theorem kaplansky_room_equation
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) :
    kaplanskyRoomInvariant p S α U +
        Module.rank (ZMod p) (kaplanskyOccupiedSubmodule p S α U) =
      ulmInvariant p α (G := G) :=
  Submodule.rank_quotient_add_rank (kaplanskyOccupiedSubmodule p S α U)

/-- A map `U : S_α^* / S_{α+1} → P_α / P_{α+1}` fails to be onto exactly when it leaves
nontrivial room in the Ulm layer. -/
theorem kaplansky_not_surjective_iff_room
    (S : AddSubgroup G) (α : Ordinal)
    (U : kaplanskyDomainQuotient p S α →+ ulmQuotient p α (G := G)) :
    ¬ Function.Surjective U ↔ Nontrivial (kaplanskyRoomQuotient p S α U) := by
  rw [Submodule.Quotient.nontrivial_iff]
  change (¬ Function.Surjective U) ↔
    LinearMap.range (kaplanskyLinearMap p S α U) ≠ ⊤
  rw [ne_eq, LinearMap.range_eq_top]
  rfl

omit hp in
/-- Every `x ∈ S_α^*` has a correction `y ∈ G_{α+1}` with `p y = p x`, because
`p x ∈ G_{α+2} = p G_{α+1}`. -/
lemma exists_kaplanskyCorrection
    (S : AddSubgroup G) (α : Ordinal) (x : kaplanskyStar p S α) :
    ∃ y : G, y ∈ ulmSubgroup p (Order.succ α) ∧ p • y = p • (x : G) := by
  have hx := x.property.2.2
  rwa [ulmSubgroup_succ] at hx

/-- A chosen correction `y ∈ G_{α+1}` with `p y = p x`, for `x ∈ S_α^*`. The class of `x - y`
in `P_α / P_{α+1}` does not depend on the choice, since two corrections differ by an element of
`P_{α+1}`. -/
noncomputable def kaplanskyCorrection
    (S : AddSubgroup G) (α : Ordinal) (x : kaplanskyStar p S α) : G :=
  Classical.choose (exists_kaplanskyCorrection p S α x)

omit hp in
lemma kaplanskyCorrection_mem
    (S : AddSubgroup G) (α : Ordinal) (x : kaplanskyStar p S α) :
    kaplanskyCorrection p S α x ∈ ulmSubgroup p (Order.succ α) :=
  (Classical.choose_spec (exists_kaplanskyCorrection p S α x)).1

omit hp in
lemma kaplanskyCorrection_smul
    (S : AddSubgroup G) (α : Ordinal) (x : kaplanskyStar p S α) :
    p • kaplanskyCorrection p S α x = p • (x : G) :=
  (Classical.choose_spec (exists_kaplanskyCorrection p S α x)).2

/-- The element `x - y ∈ P_α`, for `x ∈ S_α^*` and its chosen correction `y`: it lies in `G_α`
and is killed by `p`. -/
noncomputable def kaplanskySocleRep
    (S : AddSubgroup G) (α : Ordinal) (x : kaplanskyStar p S α) :
    pSocleAt p α (G := G) := by
  refine ⟨(x : G) - kaplanskyCorrection p S α x, ?_⟩
  rw [mem_pSocleAt]
  constructor
  · rw [smul_sub, kaplanskyCorrection_smul]
    simp
  · exact (ulmSubgroup p α).sub_mem x.property.2.1
      (ulmSubgroup_antitone p (Order.le_succ α)
        (kaplanskyCorrection_mem p S α x))

/-- The homomorphism `S_α^* → P_α / P_{α+1}` sending `x` to the class of `x - y`; it is additive
because the corrections of `x`, `x'` and `x + x'` add up modulo `G_{α+1}`. -/
noncomputable def kaplanskyPreMap
    (S : AddSubgroup G) (α : Ordinal) :
    kaplanskyStar p S α →+ ulmQuotient p α (G := G) where
  toFun x := (ulmDenSubmodule p α).mkQ (kaplanskySocleRep p S α x)
  map_zero' := by
    apply (Submodule.Quotient.mk_eq_zero _).2
    change (kaplanskySocleRep p S α 0 : G) ∈
      pSocleAt p (Order.succ α) (G := G)
    rw [mem_pSocleAt]
    refine ⟨(kaplanskySocleRep p S α 0).property.1, ?_⟩
    change (0 : G) - kaplanskyCorrection p S α 0 ∈
      ulmSubgroup p (Order.succ α)
    simpa using (ulmSubgroup p (Order.succ α)).neg_mem
      (kaplanskyCorrection_mem p S α 0)
  map_add' x y := by
    rw [← LinearMap.map_add]
    apply (Submodule.Quotient.eq _).2
    change ((kaplanskySocleRep p S α (x + y) -
      (kaplanskySocleRep p S α x + kaplanskySocleRep p S α y) :
        pSocleAt p α (G := G)) : G) ∈
      pSocleAt p (Order.succ α) (G := G)
    rw [mem_pSocleAt]
    refine ⟨(kaplanskySocleRep p S α (x + y) -
      (kaplanskySocleRep p S α x + kaplanskySocleRep p S α y)).property.1, ?_⟩
    change ((x : G) + y - kaplanskyCorrection p S α (x + y)) -
        (((x : G) - kaplanskyCorrection p S α x) +
          ((y : G) - kaplanskyCorrection p S α y)) ∈
      ulmSubgroup p (Order.succ α)
    have hx := kaplanskyCorrection_mem p S α x
    have hy := kaplanskyCorrection_mem p S α y
    have hxy := kaplanskyCorrection_mem p S α (x + y)
    have hmem :
        kaplanskyCorrection p S α x + kaplanskyCorrection p S α y -
            kaplanskyCorrection p S α (x + y) ∈
          ulmSubgroup p (Order.succ α) :=
      (ulmSubgroup p (Order.succ α)).sub_mem
        ((ulmSubgroup p (Order.succ α)).add_mem hx hy) hxy
    convert hmem using 1
    abel

/-- **Kaplansky's map** `S_α^* / S_{α+1} → P_α / P_{α+1}`: the class of `x ∈ S_α^*` goes to the
class of `x - y`, where `y ∈ G_{α+1}` and `p y = p x`. It is well defined because for
`x ∈ S_{α+1}` the element `x - y` lies in `P_{α+1}`. -/
noncomputable def kaplanskyMap
    (S : AddSubgroup G) (α : Ordinal) :
    kaplanskyDomainQuotient p S α →+
      ulmQuotient p α (G := G) :=
  QuotientAddGroup.lift (stageAtSuccInStar p S α)
    (kaplanskyPreMap p S α) (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      change (kaplanskySocleRep p S α x : G) ∈
        pSocleAt p (Order.succ α) (G := G)
      rw [mem_pSocleAt]
      refine ⟨(kaplanskySocleRep p S α x).property.1, ?_⟩
      exact (ulmSubgroup p (Order.succ α)).sub_mem hx.2
        (kaplanskyCorrection_mem p S α x))

/-- Kaplansky's map is injective: if `x - y ∈ P_{α+1}` with `y ∈ G_{α+1}`, then
`x ∈ G_{α+1}`, so `x ∈ S_{α+1}`. -/
theorem kaplanskyMap_injective
    (S : AddSubgroup G) (α : Ordinal) :
    Function.Injective (kaplanskyMap p S α) := by
  rw [injective_iff_map_eq_zero]
  refine fun x ↦ Quotient.inductionOn x fun a ha ↦ ?_
  simp only [kaplanskyMap] at ha
  have hrep : (kaplanskySocleRep p S α a : G) ∈ pSocleAt p (Order.succ α) (G := G) :=
    (Submodule.Quotient.mk_eq_zero _).1 ha
  apply (QuotientAddGroup.eq_zero_iff _).2
  change (a : G) ∈ stageAt p S (Order.succ α)
  refine ⟨a.property.1, ?_⟩
  have hsum : (kaplanskySocleRep p S α a : G) + kaplanskyCorrection p S α a = a :=
    sub_add_cancel (a : G) (kaplanskyCorrection p S α a)
  rw [← hsum]
  exact (ulmSubgroup p (Order.succ α)).add_mem hrep.2 (kaplanskyCorrection_mem p S α a)

/-- The range of Kaplansky's map is `((S + G_{α+1}) ∩ P_α) / P_{α+1}`, the part of the Ulm layer
occupied by `S`. -/
theorem kaplanskyMap_range
    (S : AddSubgroup G) (α : Ordinal) :
    LinearMap.range (kaplanskyLinearMap p S α (kaplanskyMap p S α)) =
      relativeOccupiedSubmodule p S α := by
  ext z
  constructor
  · -- `x - y` with `x ∈ S` and `y ∈ G_{α+1}` lies in `S + G_{α+1}`.
    rintro ⟨q, rfl⟩
    refine Quotient.inductionOn q ?_
    intro a
    change (ulmDenSubmodule p α).mkQ (kaplanskySocleRep p S α a) ∈
      relativeOccupiedSubmodule p S α
    apply (Submodule.mem_map).2
    refine ⟨kaplanskySocleRep p S α a, ?_, rfl⟩
    change (kaplanskySocleRep p S α a : G) ∈
      pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α))
    refine ⟨(kaplanskySocleRep p S α a).property, ?_⟩
    change (a : G) - kaplanskyCorrection p S α a ∈
      S ⊔ ulmSubgroup p (Order.succ α)
    simpa [sub_eq_add_neg] using AddSubgroup.add_mem_sup a.property.1
      ((ulmSubgroup p (Order.succ α)).neg_mem
        (kaplanskyCorrection_mem p S α a))
  · -- Conversely, write `v ∈ P_α` as `s + g` with `s ∈ S` and `g ∈ G_{α+1}`. Then
    -- `s = v - g ∈ S_α^*`, and its image `s - y` differs from `v` by `-y - g ∈ G_{α+1}`.
    intro hz
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).1 hz
    change (v : G) ∈ pSocleAt p α ⊓
      (S ⊔ ulmSubgroup p (Order.succ α)) at hv
    obtain ⟨s, hs, g, hg, hsg⟩ := AddSubgroup.mem_sup.mp hv.2
    have hs_eq : s = (v : G) - g := by
      rw [← hsg]
      abel
    let a : kaplanskyStar p S α := ⟨s, hs, by
      rw [hs_eq]
      exact (ulmSubgroup p α).sub_mem v.property.2
        (ulmSubgroup_antitone p (Order.le_succ α) hg), by
      rw [hs_eq, smul_sub]
      have hvp : p • (v : G) = 0 := v.property.1
      rw [hvp]
      have hpg : p • g ∈ ulmSubgroup p (Order.succ (Order.succ α)) := by
        rw [ulmSubgroup_succ]
        exact ⟨g, hg, rfl⟩
      simpa only [_root_.zero_sub] using
        (ulmSubgroup p (Order.succ (Order.succ α))).neg_mem hpg⟩
    refine ⟨(QuotientAddGroup.mk' (stageAtSuccInStar p S α)) a, ?_⟩
    change (ulmDenSubmodule p α).mkQ (kaplanskySocleRep p S α a) =
      (ulmDenSubmodule p α).mkQ v
    apply (Submodule.Quotient.eq _).2
    change ((kaplanskySocleRep p S α a - v :
      pSocleAt p α (G := G)) : G) ∈
        pSocleAt p (Order.succ α) (G := G)
    rw [mem_pSocleAt]
    refine ⟨(kaplanskySocleRep p S α a - v).property.1, ?_⟩
    have hc := kaplanskyCorrection_mem p S α a
    have hsum :
        -kaplanskyCorrection p S α a - g ∈
          ulmSubgroup p (Order.succ α) :=
      (ulmSubgroup p (Order.succ α)).sub_mem
        ((ulmSubgroup p (Order.succ α)).neg_mem hc) hg
    change (s - kaplanskyCorrection p S α a) - (v : G) ∈
      ulmSubgroup p (Order.succ α)
    rw [← hsg]
    convert hsum using 1
    abel

/-- The Hill quotient `P_α / ((S + G_{α+1}) ∩ P_α)` is nontrivial exactly when some `v ∈ P_α`
of height exactly `α` is proper over `S`. -/
theorem relativeUlmQuotient_nontrivial_iff_proper
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    Nontrivial (relativeUlmQuotient p S α) ↔
      ∃ v : G, v ∈ pSocleAt p α (G := G) ∧
        v ∉ ulmSubgroup p (Order.succ α) (G := G) ∧
        IsProper p S v := by
  constructor
  · intro hroom
    rw [Submodule.Quotient.nontrivial_iff] at hroom
    obtain ⟨v, _, hv⟩ :=
      IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hroom)
    have hv' : (v : G) ∉ pSocleAt p α ⊓ (S ⊔ ulmSubgroup p (Order.succ α)) := hv
    have hvSucc : (v : G) ∉ ulmSubgroup p (Order.succ α) := by
      intro hvs
      exact hv' ⟨v.property, AddSubgroup.mem_sup_right hvs⟩
    refine ⟨v, v.property, hvSucc, ?_⟩
    intro s
    apply ulmHeight_le_of_mem_imp p ((v : G) + s) v
    intro β hvsum
    by_cases hβα : β ≤ α
    · exact ulmSubgroup_antitone p hβα v.property.2
    · have hsucc : Order.succ α ≤ β :=
        Order.succ_le_iff.mpr (lt_of_not_ge hβα)
      have hvsumSucc :
          (v : G) + s ∈ ulmSubgroup p (Order.succ α) :=
        ulmSubgroup_antitone p hsucc hvsum
      exfalso
      apply hv'
      refine ⟨v.property, ?_⟩
      have heq : (v : G) = (-s : G) + ((v : G) + s) := by
        abel
      rw [heq]
      exact AddSubgroup.add_mem_sup (S.neg_mem s.property) hvsumSucc
  · rintro ⟨v, hvP, hvSucc, hvProper⟩
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    let vP : pSocleAt p α (G := G) := ⟨v, hvP⟩
    have hvden : vP ∈ relativeUlmSubmodule p S α := by
      change vP ∈ hillSubmodule p S α
      rw [htop]
      trivial
    change v ∈ pSocleAt p α ⊓
      (S ⊔ ulmSubgroup p (Order.succ α)) at hvden
    obtain ⟨s, hs, g, hg, hsg⟩ := AddSubgroup.mem_sup.mp hvden.2
    have heq : v + -s = g := by
      rw [← hsg]
      abel
    exact (isProper_iff_forall_not_mem_succ p S hvP.2 hvSucc).1 hvProper
      ⟨-s, S.neg_mem hs⟩ (by simpa [heq] using hg)

/-- Kaplansky's map at `α` fails to be onto exactly when some `v ∈ P_α` of height exactly `α`
is proper over `S`. -/
theorem kaplanskyMap_not_surjective_iff_proper
    (S : AddSubgroup G) (α : Ordinal.{0}) :
    ¬ Function.Surjective (kaplanskyMap p S α) ↔
      ∃ v : G, v ∈ pSocleAt p α (G := G) ∧
        v ∉ ulmSubgroup p (Order.succ α) (G := G) ∧
        IsProper p S v := by
  rw [kaplansky_not_surjective_iff_room p S α (kaplanskyMap p S α),
    Submodule.Quotient.nontrivial_iff]
  change LinearMap.range
      (kaplanskyLinearMap p S α (kaplanskyMap p S α)) ≠ ⊤ ↔ _
  rw [kaplanskyMap_range p S α, ← Submodule.Quotient.nontrivial_iff,
    (occupiedQuotientEquivRelative p S α).toEquiv.nontrivial_congr]
  exact relativeUlmQuotient_nontrivial_iff_proper p S α

/-- **Kaplansky's range lemma.** There is an injective map `S_α^* / S_{α+1} → P_α / P_{α+1}`
that fails to be onto exactly when some `v ∈ P_α` of height exactly `α` is proper over `S`;
namely `kaplanskyMap`. -/
lemma kaplansky_range_lemma (S : AddSubgroup G) (α : Ordinal.{0}) :
    ∃ U : kaplanskyDomainQuotient p S α →+
        ulmQuotient p α (G := G),
      Function.Injective U ∧
      (¬ Function.Surjective U ↔
        ∃ v : G, v ∈ pSocleAt p α (G := G) ∧
          v ∉ ulmSubgroup p (Order.succ α) (G := G) ∧
          IsProper p S v) :=
  ⟨kaplanskyMap p S α, kaplanskyMap_injective p S α,
    kaplanskyMap_not_surjective_iff_proper p S α⟩

/-! ## Stages of the back-and-forth construction -/

/-- A stage of Kaplansky's back-and-forth construction: finite subgroups `A ≤ G` and `B ≤ H`
with a height-preserving isomorphism `e : A ≅ B` (heights computed in `G` and `H`). -/
structure UlmStage where
  /-- The finite subgroup of `G`. -/
  A : AddSubgroup G
  /-- The finite subgroup of `H`. -/
  B : AddSubgroup H
  /-- `A` is finite. -/
  hAfinite : Set.Finite (A : Set G)
  /-- `B` is finite. -/
  hBfinite : Set.Finite (B : Set H)
  /-- The isomorphism `A ≅ B`. -/
  e : A ≃+ B
  /-- `x ∈ G_β ↔ e x ∈ H_β` for every `x ∈ A` and every ordinal `β`. -/
  hφ : IsHeightPresOn p e.toAddMonoidHom

/-- A stage at height `α`: an isomorphism `e : A ≅ B` between finite subgroups that preserves
membership in `G_α`, `G_{α+1}` and `G_{α+2}`. This is all that the choice of an image at
height `α` uses, so these constructions also apply to isomorphisms that preserve heights only
below a cutoff ordinal. -/
structure UlmStageAt (α : Ordinal.{0}) where
  /-- The finite subgroup of `G`. -/
  A : AddSubgroup G
  /-- The finite subgroup of `H`. -/
  B : AddSubgroup H
  /-- `A` is finite. -/
  hAfinite : Set.Finite (A : Set G)
  /-- `B` is finite. -/
  hBfinite : Set.Finite (B : Set H)
  /-- The isomorphism `A ≅ B`. -/
  e : A ≃+ B
  /-- `e` preserves membership in `G_α`. -/
  hφ_at : ∀ x : A,
    ((x : G) ∈ ulmSubgroup p α (G := G) ↔
      (e x : H) ∈ ulmSubgroup p α (G := H))
  /-- `e` preserves membership in `G_{α+1}`. -/
  hφ_succ : ∀ x : A,
    ((x : G) ∈ ulmSubgroup p (Order.succ α) (G := G) ↔
      (e x : H) ∈ ulmSubgroup p (Order.succ α) (G := H))
  /-- `e` preserves membership in `G_{α+2}`. -/
  hφ_succSucc : ∀ x : A,
    ((x : G) ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := G) ↔
      (e x : H) ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := H))

/-- A height-preserving stage, viewed as a stage at height `α`. -/
def UlmStage.at (s : UlmStage p (G := G) (H := H)) (α : Ordinal.{0}) :
    UlmStageAt p (G := G) (H := H) α where
  A := s.A
  B := s.B
  hAfinite := s.hAfinite
  hBfinite := s.hBfinite
  e := s.e
  hφ_at := fun x ↦ s.hφ x α
  hφ_succ := fun x ↦ s.hφ x (Order.succ α)
  hφ_succSucc := fun x ↦ s.hφ x (Order.succ (Order.succ α))

/-- The inverse stage `e⁻¹ : B ≅ A`, from `H` to `G`. -/
noncomputable def UlmStage.symm (s : UlmStage p (G := G) (H := H)) :
    UlmStage p (G := H) (H := G) where
  A := s.B
  B := s.A
  hAfinite := s.hBfinite
  hBfinite := s.hAfinite
  e := s.e.symm
  hφ := by
    intro b α
    simpa using (s.hφ (s.e.symm b) α).symm

/-- A stage `e : A ≅ B` at height `α` restricts to an isomorphism `A_α^* ≅ B_α^*`. -/
noncomputable def kaplanskyStarEquiv
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α) :
    kaplanskyStar p s.A α ≃+ kaplanskyStar p s.B α where
  toFun x := by
    refine ⟨(s.e ⟨(x : G), x.property.1⟩ : H), ?_⟩
    refine ⟨(s.e ⟨(x : G), x.property.1⟩).prop,
      (s.hφ_at ⟨(x : G), x.property.1⟩).mp x.property.2.1, ?_⟩
    have hpxA : p • (x : G) ∈ s.A := s.A.nsmul_mem x.property.1 p
    have hmap :
        p • (s.e ⟨(x : G), x.property.1⟩ : H) =
          (s.e ⟨p • (x : G), hpxA⟩ : H) := by
      exact
        (congrArg Subtype.val
          (map_nsmul s.e p ⟨(x : G), x.property.1⟩)).symm
    rw [hmap]
    exact
      (s.hφ_succSucc ⟨p • (x : G), hpxA⟩).mp x.property.2.2
  invFun y := by
    refine ⟨(s.e.symm ⟨(y : H), y.property.1⟩ : G), ?_⟩
    have heinv :
        s.e (s.e.symm ⟨(y : H), y.property.1⟩) =
          ⟨(y : H), y.property.1⟩ := s.e.apply_symm_apply _
    refine ⟨(s.e.symm ⟨(y : H), y.property.1⟩).prop, ?_, ?_⟩
    · apply (s.hφ_at (s.e.symm ⟨(y : H), y.property.1⟩)).mpr
      simpa [heinv] using y.property.2.1
    ·
      have hpxA :
          p • (s.e.symm ⟨(y : H), y.property.1⟩ : G) ∈ s.A :=
        s.A.nsmul_mem (s.e.symm ⟨(y : H), y.property.1⟩).prop p
      apply
        (s.hφ_succSucc
          ⟨p • (s.e.symm ⟨(y : H), y.property.1⟩ : G), hpxA⟩).mpr
      have hmap :
          (s.e
            ⟨p • (s.e.symm ⟨(y : H), y.property.1⟩ : G), hpxA⟩ : H) =
            p • (y : H) := by
        calc
          (s.e
              ⟨p • (s.e.symm ⟨(y : H), y.property.1⟩ : G), hpxA⟩ : H) =
              p • (s.e (s.e.symm ⟨(y : H), y.property.1⟩) : H) := by
                exact congrArg Subtype.val
                  (map_nsmul s.e
                    p (s.e.symm ⟨(y : H), y.property.1⟩))
          _ = p • (y : H) := by
                rw [congrArg Subtype.val heinv]
      simpa [hmap] using y.property.2.2
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_add' x y := by
    ext
    simpa using congrArg Subtype.val
      (s.e.map_add ⟨(x : G), x.property.1⟩ ⟨(y : G), y.property.1⟩)

omit hp in
/-- The isomorphism `A_α^* ≅ B_α^*` carries `A_{α+1}` onto `B_{α+1}`. -/
lemma kaplanskyStarEquiv_map_stageAtSucc
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α) :
    (stageAtSuccInStar p s.A α).map
        (kaplanskyStarEquiv p s).toAddMonoidHom =
      stageAtSuccInStar p s.B α := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change
      ((kaplanskyStarEquiv p s x : kaplanskyStar p s.B α) : H) ∈
        stageAt p s.B (Order.succ α)
    change (x : G) ∈ stageAt p s.A (Order.succ α) at hx
    refine ⟨(kaplanskyStarEquiv p s x).property.1, ?_⟩
    change
      (s.e ⟨(x : G), x.property.1⟩ : H) ∈
        ulmSubgroup p (Order.succ α)
    exact (s.hφ_succ ⟨(x : G), x.property.1⟩).mp hx.2
  · intro hy
    let x : kaplanskyStar p s.A α :=
      (kaplanskyStarEquiv p s).symm y
    refine ⟨x, ?_, (kaplanskyStarEquiv p s).apply_symm_apply y⟩
    change (x : G) ∈ stageAt p s.A (Order.succ α)
    change (y : H) ∈ stageAt p s.B (Order.succ α) at hy
    refine ⟨x.property.1, ?_⟩
    apply (s.hφ_succ ⟨(x : G), x.property.1⟩).mpr
    have heq :
        (s.e ⟨(x : G), x.property.1⟩ : H) = (y : H) := by
      simp [x, kaplanskyStarEquiv]
    change
      (s.e ⟨(x : G), x.property.1⟩ : H) ∈
        ulmSubgroup p (Order.succ α)
    rw [heq]
    exact hy.2

/-- A stage `e : A ≅ B` at height `α` induces an isomorphism
`A_α^* / A_{α+1} ≅ B_α^* / B_{α+1}` between the sources of Kaplansky's maps. -/
noncomputable def kaplanskyDomainEquiv
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α) :
    kaplanskyDomainQuotient p s.A α ≃+
      kaplanskyDomainQuotient p s.B α :=
  QuotientAddGroup.congr
    (stageAtSuccInStar p s.A α)
    (stageAtSuccInStar p s.B α)
    (kaplanskyStarEquiv p s)
    (kaplanskyStarEquiv_map_stageAtSucc p s)

/-- The sources `A_α^* / A_{α+1}` and `B_α^* / B_{α+1}` of Kaplansky's maps on the two sides of
a stage at height `α` have the same dimension over `ℤ/p`. -/
theorem kaplanskyDomain_rank_eq
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α) :
    Module.rank (ZMod p) (kaplanskyDomainQuotient p s.A α) =
      Module.rank (ZMod p) (kaplanskyDomainQuotient p s.B α) :=
  LinearEquiv.rank_eq <| LinearEquiv.ofBijective
    ((kaplanskyDomainEquiv p s).toAddMonoidHom.toZModLinearMap p)
    (kaplanskyDomainEquiv p s).bijective

/-- For a finite subgroup `S`, the source `S_α^* / S_{α+1}` of Kaplansky's map is
finite-dimensional over `ℤ/p`. -/
theorem kaplanskyDomain_module_finite
    (S : AddSubgroup G) (hSfinite : Set.Finite (S : Set G))
    (α : Ordinal.{0}) :
    Module.Finite (ZMod p) (kaplanskyDomainQuotient p S α) := by
  have : Finite (kaplanskyStar p S α) := (hSfinite.subset fun _ hx ↦ hx.1).to_subtype
  have : Finite (kaplanskyDomainQuotient p S α) :=
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (stageAtSuccInStar p S α))
  infer_instance

/-- If `f_G(α) = f_H(α)` and Kaplansky's map for `A` at `α` is not onto, then neither is the
map for `B`, for any stage `e : A ≅ B` at height `α`.

Finiteness of `A` and `B` is essential: the two maps are injective with isomorphic
finite-dimensional sources, and an injective linear map between spaces of the same finite
dimension is onto. -/
theorem kaplansky_not_surjective_transfer
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α)
    (hinv :
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H))
    (hGroom : ¬ Function.Surjective (kaplanskyMap p s.A α)) :
    ¬ Function.Surjective (kaplanskyMap p s.B α) := by
  intro hHsurj
  let DA := kaplanskyDomainQuotient p s.A α
  let PG := ulmQuotient p α (G := G)
  let UG : DA →ₗ[ZMod p] PG := kaplanskyLinearMap p s.A α (kaplanskyMap p s.A α)
  have : Module.Finite (ZMod p) DA := kaplanskyDomain_module_finite p s.A s.hAfinite α
  -- On the `H` side the map is bijective, so `dim DA = dim (B_α^* / B_{α+1}) = f_H(α) = f_G(α)`.
  let EH : kaplanskyDomainQuotient p s.B α ≃ₗ[ZMod p] ulmQuotient p α (G := H) :=
    LinearEquiv.ofBijective (kaplanskyLinearMap p s.B α (kaplanskyMap p s.B α))
      ⟨kaplanskyMap_injective p s.B α, hHsurj⟩
  have hrankPG_nat : Module.rank (ZMod p) PG = (Module.finrank (ZMod p) DA : Cardinal) :=
    (((kaplanskyDomain_rank_eq p s).trans EH.rank_eq).trans hinv.symm).symm.trans
      (Module.finrank_eq_rank (R := ZMod p) (M := DA)).symm
  -- So `UG : DA → PG` is an injective map between spaces of the same finite dimension.
  have : Module.Finite (ZMod p) PG := Module.finite_of_rank_eq_nat hrankPG_nat
  have hUGinj : Function.Injective UG := kaplanskyMap_injective p s.A α
  exact hGroom <| (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Module.finrank_eq_of_rank_eq hrankPG_nat).symm).mp hUGinj

omit hp in
/-- Trivial case of the one-step extension: if `g ∈ A`, the map `φ` itself is an extension
whose domain contains `g`. -/
lemma extend_by_one_of_mem
    {A : AddSubgroup G}
    {B : AddSubgroup H} (hB : IsPure p B)
    (φ : A →+ B) (hφ : IsHeightPresOn p φ)
    {g : G} (hg : g ∈ A) :
    ∃ (A' : AddSubgroup G) (hAA' : A ≤ A') (_ : g ∈ A')
      (B' : AddSubgroup H) (_ : IsPure p B') (_ : B ≤ B')
      (φ' : A' →+ B'),
        IsHeightPresOn p φ' ∧
        ∀ a : A, (φ' ⟨a, hAA' a.prop⟩ : H) = φ a :=
  ⟨A, le_rfl, hg, B, hB, le_rfl, φ, hφ, fun _ ↦ rfl⟩

omit hp in
/-- Trivial case of the one-step extension between finitely generated pure subgroups: if
`g ∈ A`, the map `φ` itself is an extension whose domain contains `g`. -/
lemma extend_by_one_fg_of_mem
    {A : AddSubgroup G} (hA : IsPure p A) (hAfg : A.FG)
    {B : AddSubgroup H} (hB : IsPure p B) (hBfg : B.FG)
    (φ : A →+ B) (hφ : IsHeightPresOn p φ)
    {g : G} (hg : g ∈ A) :
    ∃ (A' : AddSubgroup G) (_ : IsPure p A') (_ : A'.FG) (hAA' : A ≤ A') (_ : g ∈ A')
      (B' : AddSubgroup H) (_ : IsPure p B') (_ : B'.FG) (_ : B ≤ B')
      (φ' : A' →+ B'),
        IsHeightPresOn p φ' ∧
        ∀ a : A, (φ' ⟨a, hAA' a.prop⟩ : H) = φ a :=
  ⟨A, hA, hAfg, le_rfl, hg, B, hB, hBfg, le_rfl, φ, hφ, fun _ ↦ rfl⟩

/-! ## Adjoining one element -/

/-- `A + ⟨g⟩`, the subgroup generated by `A` and `g`. -/
def adjoinElem (A : AddSubgroup G) (g : G) : AddSubgroup G :=
  A ⊔ AddSubgroup.closure ({g} : Set G)

lemma le_adjoinElem (A : AddSubgroup G) (g : G) : A ≤ adjoinElem A g :=
  le_sup_left

lemma mem_adjoinElem_right (A : AddSubgroup G) (g : G) :
    g ∈ adjoinElem A g :=
  AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (Set.mem_singleton g))

/-- `A + ⟨g⟩` is finitely generated when `A` is. -/
lemma adjoinElem_fg {A : AddSubgroup G} (hAfg : A.FG) (g : G) :
    (adjoinElem A g).FG :=
  hAfg.sup ((AddSubgroup.fg_iff _).2 ⟨{g}, rfl, Set.finite_singleton g⟩)

/-- In a `p`-group, `A + ⟨g⟩` is finite when `A` is: it is finitely generated and torsion. -/
lemma adjoinElem_finite
    (hG : IsPrimaryPGroup p G)
    {A : AddSubgroup G} (hAfinite : Set.Finite (A : Set G)) (g : G) :
    Set.Finite (adjoinElem A g : Set G) := by
  have : AddGroup.FG (adjoinElem A g) := (AddGroup.fg_iff_addSubgroup_fg _).2 <|
    adjoinElem_fg ((AddSubgroup.fg_iff A).2 ⟨(A : Set G), by simp, hAfinite⟩) g
  have : Finite (adjoinElem A g) := AddCommGroup.finite_of_fg_isAddTorsion _ fun z ↦ by
    obtain ⟨n, hn⟩ := hG (z : G)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n, pow_pos hp.out.pos n, Subtype.ext hn⟩
  exact (Set.finite_range ((↑) : adjoinElem A g → G)).subset fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩

/-- `A + ⟨g⟩ = A ⊔ ℤ g`. -/
lemma adjoinElem_eq_sup_zmultiples (A : AddSubgroup G) (g : G) :
    adjoinElem A g = A ⊔ AddSubgroup.zmultiples g := by
  unfold adjoinElem
  rw [AddSubgroup.zmultiples_eq_closure]

/-- The elements of `A + ⟨g⟩` are the sums `a + n g` with `a ∈ A` and `n ∈ ℤ`. -/
lemma mem_adjoinElem_iff {A : AddSubgroup G} {g x : G} :
    x ∈ adjoinElem A g ↔ ∃ a ∈ A, ∃ n : ℤ, a + n • g = x := by
  rw [adjoinElem_eq_sup_zmultiples]
  constructor
  · intro hx
    rcases (AddSubgroup.mem_sup).1 hx with ⟨a, ha, z, hz, hsum⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨n, rfl⟩
    exact ⟨a, ha, n, hsum⟩
  · rintro ⟨a, ha, n, rfl⟩
    exact AddSubgroup.add_mem_sup ha <| AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩

/-- If `g ∉ A` but `p g ∈ A`, then `k g ∈ A` only when `p ∣ k`. -/
lemma dvd_of_zsmul_mem_of_not_mem
    {A : AddSubgroup G} {g : G}
    (hg_notin : g ∉ A) (hpg_in : p • g ∈ A)
    (k : ℤ) (hk : k • g ∈ A) : (↑p : ℤ) ∣ k := by
  -- The class of `g` in `G / A` is nonzero and killed by `p`, so it has order exactly `p`.
  have horder : addOrderOf (QuotientAddGroup.mk g : G ⧸ A) = p :=
    addOrderOf_eq_prime ((QuotientAddGroup.eq_zero_iff _).2 hpg_in)
      (mt (QuotientAddGroup.eq_zero_iff _).1 hg_notin)
  exact horder ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr ((QuotientAddGroup.eq_zero_iff _).2 hk)

/-- Let `g ∉ A` with `p g ∈ A`, and let `h ∈ H` with `p h = φ (p g)`. Then
`a + n g ↦ φ a + n h` is a well-defined homomorphism on `A + ⟨g⟩` extending `φ` and sending `g`
to `h`. (Its codomain is `H`, written as the subgroup `⊤`.) -/
lemma socle_extend_build_map
    {A : AddSubgroup G} {B : AddSubgroup H}
    (φ : A →+ B)
    {g : G} (hg_notin : g ∉ A) {h : H}
    (hpg_in : p • g ∈ A)
    (hrel : p • h = (φ ⟨p • g, hpg_in⟩ : H)) :
    ∃ φ' : adjoinElem A g →+ (⊤ : AddSubgroup H),
      (∀ a : A, (φ' ⟨a, le_adjoinElem (A := A) (g := g) a.prop⟩ : H) = φ a) ∧
      (φ' ⟨g, mem_adjoinElem_right (A := A) g⟩ : H) = h := by
  let ψ : A × ℤ →+ adjoinElem A g :=
    { toFun := fun z ↦
        ⟨(z.1 : G) + z.2 • g, (mem_adjoinElem_iff (A := A) (g := g)).2 ⟨z.1, z.1.prop, z.2, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [add_assoc, add_left_comm, add_zsmul] }
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    rcases (mem_adjoinElem_iff (A := A) (g := g) (x := (x : G))).1 x.prop with ⟨a, ha, n, hn⟩
    exact ⟨(⟨a, ha⟩, n), by ext; exact hn⟩
  let χ : A × ℤ →+ H :=
    { toFun := fun z ↦ (φ z.1 : H) + z.2 • h
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_assoc, add_left_comm, add_comm, add_zsmul] }
  -- `χ` carries `ψ`'s kernel: a relation forces `p ∣ z.2`, and then `hrel` turns
  -- the `h`-component into the `φ`-image of the `A`-component.
  have hker : ψ.ker ≤ χ.ker := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    have hz0 : ((z.1 : G) + z.2 • g : G) = 0 :=
      congrArg (fun t : adjoinElem A g ↦ (t : G)) hz
    have hzA : z.2 • g ∈ A := by
      rw [show z.2 • g = -((z.1 : A) : G) by
        rw [eq_neg_iff_add_eq_zero]; simpa [add_comm] using hz0]
      exact A.neg_mem z.1.prop
    obtain ⟨k, hk⟩ := dvd_of_zsmul_mem_of_not_mem p hg_notin hpg_in z.2 hzA
    have hzA0 : z.1 + k • ⟨p • g, hpg_in⟩ = 0 :=
      Subtype.ext (by
        simpa [hk, mul_zsmul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using hz0)
    calc
      χ z = (φ z.1 : H) + ((p : ℤ) * k) • h := by simp [χ, hk]
      _ = (φ z.1 : H) + k • (p • h) := by simp [mul_zsmul, Int.mul_comm]
      _ = (φ z.1 : H) + k • (φ ⟨p • g, hpg_in⟩ : H) := by rw [hrel]
      _ = (φ (z.1 + k • ⟨p • g, hpg_in⟩) : H) := by simp [map_add, map_zsmul]
      _ = 0 := by simp [hzA0]
  let φ0 : adjoinElem A g →+ H := ψ.liftOfSurjective hψ_surj ⟨χ, hker⟩
  have hφ0ψ : ∀ z : A × ℤ, φ0 (ψ z) = χ z := fun z ↦ by simp [φ0]
  refine ⟨φ0.codRestrict ⊤ fun x ↦ by simp, fun a ↦ ?_, ?_⟩
  · have hψa : ψ (a, 0) = ⟨(a : G), le_adjoinElem (A := A) (g := g) a.prop⟩ := by ext; simp [ψ]
    show φ0 ⟨(a : G), le_adjoinElem (A := A) (g := g) a.prop⟩ = φ a
    rw [← hψa]
    simpa [χ] using hφ0ψ (a, 0)
  · have hψg : ψ (0, 1) = ⟨g, mem_adjoinElem_right (A := A) g⟩ := by ext; simp [ψ]
    show φ0 ⟨g, mem_adjoinElem_right (A := A) g⟩ = h
    rw [← hψg]
    simpa [χ] using hφ0ψ (0, 1)

/-- In the situation of `socle_extend_build_map`, `φ (k g) = k h` whenever `k g ∈ A`. -/
lemma phi_zsmul_eq_zsmul_h
    {A : AddSubgroup G} {B : AddSubgroup H}
    (φ : A →+ B)
    {g : G} (hg_notin : g ∉ A) (hpg_in : p • g ∈ A)
    {h : H} (hh_eq : p • h = (↑(φ ⟨p • g, hpg_in⟩) : H))
    (k : ℤ) (hk : k • g ∈ A) :
    (↑(φ ⟨k • g, hk⟩) : H) = k • h := by
  obtain ⟨m, hm⟩ := dvd_of_zsmul_mem_of_not_mem (p := p) hg_notin hpg_in k hk
  calc
    (↑(φ ⟨k • g, hk⟩) : H)
        = (↑(φ ⟨m • (p • g), by
              simpa [hm, mul_zsmul, Int.mul_comm, Int.mul_left_comm,
                Int.mul_assoc] using hk⟩) : H) := by
            congr 2
            simp [hm, mul_zsmul, Int.mul_comm]
    _ = m • (↑(φ ⟨p • g, hpg_in⟩) : H) := by
          have hmap :
              φ ⟨m • (p • g), by
                exact A.zsmul_mem hpg_in m⟩ = m • φ ⟨p • g, hpg_in⟩ := by
            exact φ.map_zsmul m ⟨p • g, hpg_in⟩
          exact congrArg Subtype.val hmap
    _ = m • (p • h) := by
          rw [← hh_eq]
    _ = k • h := by
          simp [hm, mul_zsmul, Int.mul_comm]

/-- Well-definedness of `a + n g ↦ φ a + n h` (when `g ∉ A`, `p g ∈ A` and `p h = φ (p g)`):
two representations `a₁ + n₁ g = a₂ + n₂ g` give the same value. -/
lemma extend_well_defined
    {A : AddSubgroup G} {B : AddSubgroup H}
    (φ : A →+ B)
    {g : G} (hg_notin : g ∉ A) (hpg_in : p • g ∈ A)
    {h : H} (hh_eq : p • h = (↑(φ ⟨p • g, hpg_in⟩) : H))
    {a₁ a₂ : G} {n₁ n₂ : ℤ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (heq : a₁ + n₁ • g = a₂ + n₂ • g) :
    (↑(φ ⟨a₁, ha₁⟩) : H) + n₁ • h = (↑(φ ⟨a₂, ha₂⟩) : H) + n₂ • h := by
  -- `a₁ - a₂ = (n₂ - n₁) g ∈ A`, so `φ a₁ - φ a₂ = φ ((n₂ - n₁) g) = (n₂ - n₁) h`.
  have hrepr : a₁ - a₂ = (n₂ - n₁) • g := by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, heq, add_comm]
  have hkg : (n₂ - n₁) • g ∈ A := hrepr ▸ A.sub_mem ha₁ ha₂
  have hsame : (⟨a₁ - a₂, A.sub_mem ha₁ ha₂⟩ : A) = ⟨(n₂ - n₁) • g, hkg⟩ := Subtype.ext hrepr
  have hdiff : (φ ⟨a₁, ha₁⟩ : H) - (φ ⟨a₂, ha₂⟩ : H) = (n₂ - n₁) • h := by
    rw [← phi_zsmul_eq_zsmul_h p φ hg_notin hpg_in hh_eq (n₂ - n₁) hkg, ← hsame]
    exact (congrArg Subtype.val (φ.map_sub ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)).symm
  rw [sub_eq_iff_eq_add] at hdiff
  rw [hdiff, sub_smul]
  abel

/-- Let `x` have height exactly `α`, be proper over `A`, and satisfy `p x ∈ A`. If `p ∤ n`,
then no `a + n x` with `a ∈ A` lies in `G_{α+1}`: otherwise, inverting `n` modulo `p` would move
`x` itself into `G_{α+1}` by an element of `A`. -/
lemma not_mem_succ_add_zsmul_of_proper
    {A : AddSubgroup G} {x : G} {α : Ordinal.{0}}
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hxProper : IsProper p A x)
    (hpxA : p • x ∈ A)
    (a : A) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    (a : G) + n • x ∉ ulmSubgroup p (Order.succ α) (G := G) := by
  intro hz
  -- Bézout: `u n + v p = 1` with `u = n.gcdA p` and `v = n.gcdB p`. Then
  -- `x + (u a - v p x) = u (a + n x) ∈ G_{α+1}`, contradicting properness of `x`.
  have hcop_nat : Nat.Coprime p n.natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_
    intro hdiv
    exact hn (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hdiv))
  have hcop : n.gcd ↑p = 1 := by
    rw [Int.gcd_eq_natAbs]
    simpa [Nat.gcd_comm] using hcop_nat.gcd_eq_one
  have hbez : (1 : ℤ) = n * n.gcdA ↑p + ↑p * n.gcdB ↑p := by
    simpa [hcop] using (Int.gcd_eq_gcd_ab n p)
  let pxA : A := ⟨(p : ℤ) • x, by simpa using hpxA⟩
  let s : A :=
    n.gcdA ↑p • a - n.gcdB ↑p • pxA
  have hxs :
      x + (s : G) = n.gcdA ↑p • ((a : G) + n • x) := by
    change x + (n.gcdA ↑p • (a : G) - n.gcdB ↑p • ((p : ℤ) • x)) =
      n.gcdA ↑p • ((a : G) + n • x)
    rw [smul_add, ← mul_zsmul, ← mul_zsmul]
    have hcoeff :
        (1 : ℤ) - n.gcdB ↑p * p = n.gcdA ↑p * n := by
      have hbez' :
          (1 : ℤ) = n.gcdA ↑p * n + n.gcdB ↑p * p := by
        simpa [Int.mul_comm] using hbez
      omega
    calc
      x + (n.gcdA ↑p • (a : G) - (n.gcdB ↑p * p) • x) =
          n.gcdA ↑p • (a : G) +
            ((1 : ℤ) - n.gcdB ↑p * p) • x := by
              rw [sub_zsmul, one_zsmul]
              abel
      _ = n.gcdA ↑p • (a : G) + (n.gcdA ↑p * n) • x := by
            rw [hcoeff]
  have hxsSucc : x + (s : G) ∈
      ulmSubgroup p (Order.succ α) (G := G) := by
    rw [hxs]
    exact (ulmSubgroup p (Order.succ α)).zsmul_mem hz _
  exact (isProper_iff_forall_not_mem_succ p _ hxα hxSucc).1 hxProper s hxsSucc

/-- The height calculation behind the one-step extension. Let `φ : A → B` preserve heights, and
let `x ∈ G` and `w ∈ H` both have height exactly `α`, be proper over `A` and `B` respectively,
and satisfy `p x ∈ A` and `p w = φ (p x)`. Then `a + n x ∈ G_β` iff `φ a + n w ∈ H_β`, for all
`a ∈ A`, `n ∈ ℤ` and ordinals `β`. -/
lemma proper_adjoin_rep_mem_iff
    {A : AddSubgroup G} {B : AddSubgroup H}
    (φ : A →+ B) (hφ : IsHeightPresOn p φ)
    {x : G} {w : H} {α β : Ordinal.{0}}
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hwα : w ∈ ulmSubgroup p α (G := H))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := H))
    (hxProper : IsProper p A x) (hwProper : IsProper p B w)
    (hpxA : p • x ∈ A)
    (hpw : p • w = (φ ⟨p • x, hpxA⟩ : H))
    (a : A) (n : ℤ) :
    ((a : G) + n • x ∈ ulmSubgroup p β (G := G)) ↔
      ((φ a : H) + n • w ∈ ulmSubgroup p β (G := H)) := by
  by_cases hn : (p : ℤ) ∣ n
  · -- On multiples of `p` the representative rewrites inside `A`, where `φ`
    -- preserves height by hypothesis.
    obtain ⟨k, rfl⟩ := hn
    let a' : A := a + k • ⟨p • x, hpxA⟩
    have hxrepr : (a : G) + ((p : ℤ) * k) • x = (a' : G) := by
      show (a : G) + ((p : ℤ) * k) • x = (a : G) + k • (p • x)
      simp [mul_zsmul, Int.mul_comm]
    have hwrepr : (φ a : H) + ((p : ℤ) * k) • w = (φ a' : H) := by
      show (φ a : H) + ((p : ℤ) * k) • w = (φ (a + k • ⟨p • x, hpxA⟩) : H)
      rw [map_add, map_zsmul]
      push_cast
      rw [← hpw]
      simp [mul_zsmul, Int.mul_comm]
    rw [hxrepr, hwrepr]
    exact hφ a' β
  · by_cases hβα : β ≤ α
    · -- Below the exact height both `x` and `w` are already in the filtration,
      -- so the multiple is invisible on each side.
      rw [add_zsmul_mem_iff_of_mem p (ulmSubgroup_antitone p hβα hxα) n,
        add_zsmul_mem_iff_of_mem p (ulmSubgroup_antitone p hβα hwα) n]
      exact hφ a β
    · -- Above it, properness forbids either side from reaching `G_β`.
      have hsuccβ : Order.succ α ≤ β := Order.succ_le_iff.mpr (lt_of_not_ge hβα)
      exact iff_of_false
        (fun hmem ↦ not_mem_succ_add_zsmul_of_proper p hxα hxSucc hxProper hpxA a n hn
          (ulmSubgroup_antitone p hsuccβ hmem))
        (fun hmem ↦ not_mem_succ_add_zsmul_of_proper p hwα hwSucc hwProper
            (by rw [hpw]; exact (φ ⟨p • x, hpxA⟩).prop) (φ a) n hn
          (ulmSubgroup_antitone p hsuccβ hmem))

/-- Let `φ : A → B` preserve heights, `x ∉ A` with `p x ∈ A`, and `w ∈ H` with `p w = φ (p x)`.
If `x` and `w` both have height exactly `α` and are proper over `A` and `B` respectively, then
`a + n x ↦ φ a + n w` is a height-preserving homomorphism on `A + ⟨x⟩` extending `φ`. -/
lemma socle_extend_build_map_heightPres
    {A : AddSubgroup G} {B : AddSubgroup H}
    (φ : A →+ B) (hφ : IsHeightPresOn p φ)
    {x : G} (hx_notin : x ∉ A) {w : H} {α : Ordinal.{0}}
    (hpxA : p • x ∈ A)
    (hpw : p • w = (φ ⟨p • x, hpxA⟩ : H))
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hwα : w ∈ ulmSubgroup p α (G := H))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := H))
    (hxProper : IsProper p A x) (hwProper : IsProper p B w) :
    ∃ φ' : adjoinElem A x →+ (⊤ : AddSubgroup H),
      (∀ a : A,
        (φ' ⟨a, le_adjoinElem (A := A) (g := x) a.prop⟩ : H) = φ a) ∧
      (φ' ⟨x, mem_adjoinElem_right (A := A) x⟩ : H) = w ∧
      IsHeightPresOn p φ' := by
  obtain ⟨φ', hφA, hφx⟩ :=
    socle_extend_build_map (p := p) φ hx_notin hpxA hpw
  refine ⟨φ', hφA, hφx, ?_⟩
  intro z β
  obtain ⟨a, haA, n, hrepr⟩ :=
    (mem_adjoinElem_iff (A := A) (g := x)).1 z.prop
  let aA : A := ⟨a, haA⟩
  let a' : adjoinElem A x :=
    ⟨a, le_adjoinElem (A := A) (g := x) haA⟩
  let x' : adjoinElem A x :=
    ⟨x, mem_adjoinElem_right (A := A) x⟩
  have hz : z = a' + n • x' := by
    apply Subtype.ext
    simpa [a', x'] using hrepr.symm
  have hmap :
      (φ' z : H) = (φ aA : H) + n • w := by
    rw [hz, map_add, map_zsmul]
    change (φ' a' : H) + n • (φ' x' : H) =
      (φ aA : H) + n • w
    rw [show (φ' a' : H) = φ aA by
      simpa [a', aA] using hφA aA]
    rw [show (φ' x' : H) = w by
      simpa [x'] using hφx]
  change (z : G) ∈ ulmSubgroup p β (G := G) ↔
    (φ' z : H) ∈ ulmSubgroup p β (G := H)
  rw [hmap, hz]
  change ((aA : G) + n • x ∈ ulmSubgroup p β (G := G)) ↔
    ((φ aA : H) + n • w ∈ ulmSubgroup p β (G := H))
  exact
    proper_adjoin_rep_mem_iff p φ hφ hxα hxSucc hwα hwSucc
      hxProper hwProper hpxA hpw aA n

/-- **Extension once an image is chosen.** Let `e : A ≅ B` be a stage, `x ∉ A` with `p x ∈ A`,
and `w ∈ H` with `p w = e (p x)`, where `x` and `w` both have height exactly `α` and are proper
over `A` and `B`. Then `e` extends to a stage with domain `A + ⟨x⟩`: the map
`a + n x ↦ e a + n w` preserves heights, hence is injective because `G` is reduced, and its image
is finite. -/
lemma kaplansky_extend_one_of_target
    (hG : IsReducedPGroup p G)
    (s : UlmStage p (G := G) (H := H))
    {x : G} (hx_notin : x ∉ s.A) {w : H} {α : Ordinal.{0}}
    (hpxA : p • x ∈ s.A)
    (hpw : p • w = (s.e ⟨p • x, hpxA⟩ : H))
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hwα : w ∈ ulmSubgroup p α (G := H))
    (hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := H))
    (hxProper : IsProper p s.A x) (hwProper : IsProper p s.B w) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      x ∈ s'.A ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  obtain ⟨f, hfA, hfx, hfheight⟩ :=
    socle_extend_build_map_heightPres (p := p)
      s.e.toAddMonoidHom s.hφ hx_notin hpxA hpw
      hxα hxSucc hwα hwSucc hxProper hwProper
  let A' : AddSubgroup G := adjoinElem s.A x
  let raw : A' →+ H := (⊤ : AddSubgroup H).subtype.comp f
  let B' : AddSubgroup H := AddMonoidHom.range raw
  have hf_inj : Function.Injective f := IsHeightPresOn.injective (p := p) hG hfheight
  have hrange_inj : Function.Injective raw.rangeRestrict := fun a b hab ↦
    hf_inj (Subtype.ext (by simpa [raw] using congrArg Subtype.val hab))
  have hA'finite : Set.Finite (A' : Set G) := adjoinElem_finite (p := p) hG.primary s.hAfinite x
  have : Finite A' := hA'finite.to_subtype
  let s' : UlmStage p (G := G) (H := H) :=
    { A := A'
      B := B'
      hAfinite := hA'finite
      hBfinite := Set.finite_range raw
      e := AddEquiv.ofBijective raw.rangeRestrict
        ⟨hrange_inj, AddMonoidHom.rangeRestrict_surjective raw⟩
      hφ := fun a β ↦ hfheight a β }
  have hAA : s.A ≤ s'.A := le_adjoinElem s.A x
  -- Every old target element is the image of its own preimage, which the
  -- extension still sends where `s.e` did.
  have hBB : s.B ≤ s'.B := fun b hb ↦ by
    let a : s.A := s.e.symm ⟨b, hb⟩
    refine ⟨⟨(a : G), le_adjoinElem (A := s.A) (g := x) a.prop⟩, ?_⟩
    show (f ⟨(a : G), le_adjoinElem (A := s.A) (g := x) a.prop⟩ : H) = b
    rw [hfA a]
    simp [a]
  exact ⟨s', hAA, hBB, mem_adjoinElem_right s.A x, fun a ↦ hfA a⟩

omit hp in
/-- **Kaplansky's normalization.** For a finite subgroup `A`, every coset `g + A` has a
representative `x` that is proper over `A` (of maximal height in the coset) and such that `p x`
has maximal height among the proper representatives. -/
lemma exists_kaplanskyNormalized
    {A : AddSubgroup G} (hAfinite : Set.Finite (A : Set G)) (g : G) :
    ∃ x : G,
      x - g ∈ A ∧
      IsProper p A x ∧
      ∀ y : G, y - g ∈ A → IsProper p A y →
        ulmHeight p (p • y) ≤ ulmHeight p (p • x) := by
  have hAne : (A : Set G).Nonempty := ⟨0, A.zero_mem⟩
  obtain ⟨a₀, ha₀A, ha₀max⟩ :=
    Set.exists_max_image (A : Set G) (fun a ↦ ulmHeight p (g + a))
      hAfinite hAne
  have ha₀proper : IsProper p A (g + a₀) := by
    intro a
    have haa : a₀ + (a : G) ∈ A := A.add_mem ha₀A a.prop
    simpa [add_assoc] using ha₀max (a₀ + (a : G)) haa
  let C : Set G := {a | a ∈ A ∧ IsProper p A (g + a)}
  have hCfinite : C.Finite := hAfinite.subset fun _ ha ↦ ha.1
  have hCne : C.Nonempty := ⟨a₀, ha₀A, ha₀proper⟩
  obtain ⟨a, haC, hamax⟩ :=
    Set.exists_max_image C (fun a ↦ ulmHeight p (p • (g + a)))
      hCfinite hCne
  refine ⟨g + a, by simpa using haC.1, haC.2, ?_⟩
  intro y hyA hyProper
  have hyrepr : g + (y - g) = y := by abel
  have hyC : y - g ∈ C := ⟨hyA, by simpa [hyrepr] using hyProper⟩
  simpa [hyrepr] using hamax (y - g) hyC

/-- **Choice of the image, Case I.** Let `e : A ≅ B` be a stage at height `α`, and let `x` have
height exactly `α`, be proper over `A`, satisfy `p x ∈ A`, and have `p x` of maximal height among
the proper elements of `x + A`. If `p x ∉ G_{α+2}`, there is `w ∈ H` with `p w = e (p x)` of
height exactly `α` that is proper over `B`: any root of `e (p x)` in `H_α` will do. -/
lemma exists_kaplanskyTarget_caseI
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α)
    {x : G}
    (hpxA : p • x ∈ s.A)
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hxProper : IsProper p s.A x)
    (hpxMax : ∀ y : G, y - x ∈ s.A → IsProper p s.A y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x))
    (hcaseI :
      p • x ∉ ulmSubgroup p (Order.succ (Order.succ α)) (G := G)) :
    ∃ w : H,
      p • w = (s.e ⟨p • x, hpxA⟩ : H) ∧
      w ∈ ulmSubgroup p α (G := H) ∧
      w ∉ ulmSubgroup p (Order.succ α) (G := H) ∧
      IsProper p s.B w := by
  have hxHeight : ulmHeight p x = (α : WithTop Ordinal.{0}) :=
    ulmHeight_eq_of_mem_not_mem_succ p x α hxα hxSucc
  -- Step 1: `x ∈ G_α` puts `p x` in `G_{α+1}`, so its image has a root `w ∈ H_α`.
  -- Since `p x ∉ G_{α+2}`, the root has height exactly `α`.
  have hzSucc : (s.e ⟨p • x, hpxA⟩ : H) ∈ ulmSubgroup p (Order.succ α) (G := H) :=
    (s.hφ_succ _).mp (by rw [ulmSubgroup_succ]; exact ⟨x, hxα, rfl⟩)
  have hzSuccSucc :
      (s.e ⟨p • x, hpxA⟩ : H) ∉ ulmSubgroup p (Order.succ (Order.succ α)) (G := H) :=
    fun hz ↦ hcaseI ((s.hφ_succSucc _).mpr hz)
  rw [ulmSubgroup_succ] at hzSucc
  obtain ⟨w, hwα, hpw⟩ := hzSucc
  have hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := H) := fun hw ↦
    hzSuccSucc (by rw [← hpw, ulmSubgroup_succ]; exact ⟨w, hw, rfl⟩)
  refine ⟨w, hpw, hwα, hwSucc, ?_⟩
  -- Step 2: `w` is proper over `B`. Suppose `w + t ∈ H_{α+1}` with `t ∈ B`. Then `t ∈ H_α`, so
  -- `a = e⁻¹ t ∈ G_α`, and `y = x + a` is a proper element of `x + A` of height exactly `α`.
  refine (isProper_iff_forall_not_mem_succ p s.B hwα hwSucc).2 fun t hwtSucc ↦ ?_
  have htα : (t : H) ∈ ulmSubgroup p α (G := H) := by
    simpa using (ulmSubgroup p α (G := H)).sub_mem
      (ulmSubgroup_antitone p (Order.le_succ α) hwtSucc) hwα
  let a : s.A := s.e.symm t
  have hea : s.e a = t := by simp [a]
  have haα : (a : G) ∈ ulmSubgroup p α (G := G) :=
    (s.hφ_at a).mpr (by simpa [hea] using htα)
  let y : G := x + (a : G)
  have hyα : y ∈ ulmSubgroup p α (G := G) := (ulmSubgroup p α).add_mem hxα haα
  have hySucc : y ∉ ulmSubgroup p (Order.succ α) (G := G) :=
    (isProper_iff_forall_not_mem_succ p s.A hxα hxSucc).1 hxProper a
  have hyHeight : ulmHeight p y = (α : WithTop Ordinal.{0}) :=
    ulmHeight_eq_of_mem_not_mem_succ p y α hyα hySucc
  have hyProper : IsProper p s.A y := fun b ↦ by
    rw [hyHeight, ← hxHeight]
    simpa [y, add_assoc] using hxProper (a + b)
  have hycoset : y - x ∈ s.A := by simp [y]
  have hpyA : p • y ∈ s.A := by
    simpa [y, smul_add] using s.A.add_mem hpxA (s.A.nsmul_mem a.prop p)
  -- Step 3: `e (p y) = p (w + t) ∈ H_{α+2}`, so `p y ∈ G_{α+2}`.
  have hepy : (s.e ⟨p • y, hpyA⟩ : H) = p • (w + (t : H)) := by
    have hdecomp : (⟨p • y, hpyA⟩ : s.A) = ⟨p • x, hpxA⟩ + p • a :=
      Subtype.ext (by simp [y, smul_add])
    rw [hdecomp, map_add, map_nsmul, hea]
    push_cast
    rw [← hpw, smul_add]
  have hpySuccSucc : p • y ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := G) :=
    (s.hφ_succSucc _).mpr <| by
      rw [hepy, ulmSubgroup_succ]
      exact ⟨w + (t : H), hwtSucc, rfl⟩
  -- Step 4: but maximality gives `h(p y) ≤ h(p x) ≤ α + 1`, a contradiction.
  exact absurd
    ((coe_le_ulmHeight_of_mem p (p • y) _ hpySuccSucc).trans
      ((hpxMax y hycoset hyProper).trans
        (ulmHeight_le_of_not_mem_succ p (p • x) (Order.succ α) hcaseI)))
    (not_le_of_gt (WithTop.coe_lt_coe.mpr (Order.lt_succ (Order.succ α))))

/-- **Choice of the image, Case II.** Let `e : A ≅ B` be a stage at height `α` with
`f_G(α) = f_H(α)`, and let `x` have height exactly `α`, be proper over `A`, and satisfy `p x ∈ A`.
If `p x ∈ G_{α+2}`, there is `w ∈ H` with `p w = e (p x)` of height exactly `α` that is proper
over `B`. Here Kaplansky's map does the work: subtracting from `x` a root of `p x` in `G_{α+1}`
gives an element of `P_α` of height exactly `α`, proper over `A`, so Kaplansky's map for `A` is
not onto; hence neither is the map for `B`, which yields an element `w₀ ∈ P_α` of height exactly
`α` proper over `B`, and `w` is `w₀` plus a root of `e (p x)` in `H_{α+1}`. -/
lemma exists_kaplanskyTarget_caseII
    {α : Ordinal.{0}} (s : UlmStageAt p (G := G) (H := H) α)
    {x : G}
    (hinv :
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H))
    (hpxA : p • x ∈ s.A)
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hxProper : IsProper p s.A x)
    (hcaseII :
      p • x ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := G)) :
    ∃ w : H,
      p • w = (s.e ⟨p • x, hpxA⟩ : H) ∧
      w ∈ ulmSubgroup p α (G := H) ∧
      w ∉ ulmSubgroup p (Order.succ α) (G := H) ∧
      IsProper p s.B w := by
  -- Step 1: `p x = p v` with `v ∈ G_{α+1}`, so `q = x - v ∈ P_α` has height exactly `α`
  -- and is proper over `A`.
  obtain ⟨v, hvSucc, hpv⟩ := (ulmSubgroup_succ p (Order.succ α) (G := G)) ▸ hcaseII
  let q : G := x - v
  have hpq : p • q = 0 := by simp [q, smul_sub, hpv]
  have hqα : q ∈ ulmSubgroup p α (G := G) :=
    (ulmSubgroup p α).sub_mem hxα (ulmSubgroup_antitone p (Order.le_succ α) hvSucc)
  have hqSucc : q ∉ ulmSubgroup p (Order.succ α) (G := G) := fun hq ↦ hxSucc <| by
    rw [show x = q + v by simp [q]]
    exact (ulmSubgroup p (Order.succ α)).add_mem hq hvSucc
  have hqProper : IsProper p s.A q :=
    (isProper_iff_forall_not_mem_succ p s.A hqα hqSucc).2 fun a hqa ↦
      (isProper_iff_forall_not_mem_succ p s.A hxα hxSucc).1 hxProper a <| by
        rw [show x + (a : G) = q + (a : G) + v by simp [q]; abel]
        exact (ulmSubgroup p (Order.succ α)).add_mem hqa hvSucc
  -- Step 2: so Kaplansky's map for `A` is not onto; by `f_G(α) = f_H(α)` neither is the map
  -- for `B`, which gives `w₀ ∈ P_α` of height exactly `α`, proper over `B`.
  obtain ⟨w₀, hw₀P, hw₀Succ, hw₀Proper⟩ :=
    (kaplanskyMap_not_surjective_iff_proper p s.B α).1
      (kaplansky_not_surjective_transfer p s hinv
        ((kaplanskyMap_not_surjective_iff_proper p s.A α).2
          ⟨q, (mem_pSocleAt p α q).2 ⟨hpq, hqα⟩, hqSucc, hqProper⟩))
  obtain ⟨hpw₀, hw₀α⟩ := (mem_pSocleAt p α w₀).1 hw₀P
  -- Step 3: `e (p x) ∈ H_{α+2}`, so `e (p x) = p w₂` with `w₂ ∈ H_{α+1}`, and `w = w₀ + w₂`
  -- is a root of `e (p x)` of height exactly `α`.
  obtain ⟨w₂, hw₂Succ, hpw₂⟩ :=
    (ulmSubgroup_succ p (Order.succ α) (G := H)) ▸ (s.hφ_succSucc ⟨p • x, hpxA⟩).mp hcaseII
  let w : H := w₀ + w₂
  have hpw : p • w = (s.e ⟨p • x, hpxA⟩ : H) := by simp [w, smul_add, hpw₀, hpw₂]
  have hwα : w ∈ ulmSubgroup p α (G := H) :=
    (ulmSubgroup p α).add_mem hw₀α (ulmSubgroup_antitone p (Order.le_succ α) hw₂Succ)
  have hwSucc : w ∉ ulmSubgroup p (Order.succ α) (G := H) := fun hw ↦ hw₀Succ <| by
    rw [show w₀ = w - w₂ by simp [w]]
    exact (ulmSubgroup p (Order.succ α)).sub_mem hw hw₂Succ
  refine ⟨w, hpw, hwα, hwSucc, ?_⟩
  -- Step 4: `w` and `w₀` differ by `w₂ ∈ H_{α+1}`, so `w` is proper over `B` as `w₀` is.
  refine (isProper_iff_forall_not_mem_succ p s.B hwα hwSucc).2 fun t hwt ↦
    (isProper_iff_forall_not_mem_succ p s.B hw₀α hw₀Succ).1 hw₀Proper t ?_
  rw [show w₀ + (t : H) = w + (t : H) - w₂ by simp [w]; abel]
  exact (ulmSubgroup p (Order.succ α)).sub_mem hwt hw₂Succ

/-! ## The extension lemma -/

/-- **One-step extension from a normalized element.** Let `e : A ≅ B` be a stage, and let
`x ∉ A` with `p x ∈ A` have height exactly `α`, be proper over `A`, and have `p x` of maximal
height among the proper elements of `x + A`. If `f_G(α) = f_H(α)`, then `e` extends to a stage
whose domain contains `x`. Only the Ulm invariant at the single height `α` is used. -/
lemma kaplansky_extend_one_of_normalized
    (hG : IsReducedPGroup p G)
    (s : UlmStage p (G := G) (H := H))
    {x : G} {α : Ordinal.{0}}
    (hinv : ulmInvariant p α (G := G) = ulmInvariant p α (G := H))
    (hx_notin : x ∉ s.A)
    (hpxA : p • x ∈ s.A)
    (hxα : x ∈ ulmSubgroup p α (G := G))
    (hxSucc : x ∉ ulmSubgroup p (Order.succ α) (G := G))
    (hxProper : IsProper p s.A x)
    (hpxMax : ∀ y : G, y - x ∈ s.A → IsProper p s.A y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x)) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      x ∈ s'.A ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  obtain ⟨w, hpw, hwα, hwSucc, hwProper⟩ :=
    (em (p • x ∈ ulmSubgroup p (Order.succ (Order.succ α)) (G := G))).elim
      (exists_kaplanskyTarget_caseII p (UlmStage.at (p := p) s α) hinv hpxA hxα hxSucc hxProper)
      (exists_kaplanskyTarget_caseI p (UlmStage.at (p := p) s α) hpxA hxα hxSucc hxProper
        hpxMax)
  exact kaplansky_extend_one_of_target p hG s hx_notin hpxA hpw
    hxα hxSucc hwα hwSucc hxProper hwProper

/-- **One-step extension.** Let `G` be reduced with `f_G = f_H`, let `e : A ≅ B` be a stage,
and let `p g ∈ A`. Then `e` extends to a stage whose domain contains `g`. The proof replaces `g`
by a normalized representative `x` of `g + A` (`exists_kaplanskyNormalized`) and extends at the
height of `x` (`kaplansky_extend_one_of_normalized`). -/
lemma kaplansky_extend_one
    (hG : IsReducedPGroup p G)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s : UlmStage p (G := G) (H := H)) (g : G)
    (hpgA : p • g ∈ s.A) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      g ∈ s'.A ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  by_cases hgA : g ∈ s.A
  · exact ⟨s, le_rfl, le_rfl, hgA, fun _ ↦ rfl⟩
  obtain ⟨x, hxgA, hxProper, hpxMax'⟩ :=
    exists_kaplanskyNormalized (p := p) s.hAfinite g
  have hxA : x ∉ s.A := fun hx ↦ hgA (by simpa using s.A.sub_mem hx hxgA)
  have hx0 : x ≠ 0 := fun hx ↦ hxA (hx ▸ s.A.zero_mem)
  have hpxA : p • x ∈ s.A := by simpa [smul_sub] using s.A.add_mem hpgA (s.A.nsmul_mem hxgA p)
  obtain ⟨α, hxα, hxSucc⟩ :=
    exists_ulmHeight_eq_of_ne_zero (p := p) hG hx0
  have hpxMax : ∀ y : G, y - x ∈ s.A → IsProper p s.A y →
      ulmHeight p (p • y) ≤ ulmHeight p (p • x) := fun y hyxA ↦
    hpxMax' y (by simpa using s.A.add_mem hyxA hxgA)
  obtain ⟨s', hAA, hBB, hxs', hext⟩ :=
    kaplansky_extend_one_of_normalized p hG s (hinv α) hxA hpxA
      hxα hxSucc hxProper hpxMax
  exact ⟨s', hAA, hBB, by simpa using s'.A.sub_mem hxs' (hAA hxgA), hext⟩

/-- **Kaplansky's extension lemma.** Let `G` be a reduced `p`-group and `H` an abelian group
with the same Ulm invariants. Every height-preserving isomorphism `e : A ≅ B` between finite
subgroups `A ≤ G` and `B ≤ H` extends to one whose domain contains a prescribed `g ∈ G`. Since
`p^n g = 0 ∈ A` for some `n`, this follows from the one-step extension applied to
`p^{n-1} g, …, p g, g` in turn. Only `G` needs to be reduced; the back step of the back-and-forth
construction applies the lemma to the inverse stage, with `G` and `H` exchanged. -/
lemma kaplansky_extend
    (hG : IsReducedPGroup p G)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s : UlmStage p (G := G) (H := H)) (g : G) :
    ∃ (s' : UlmStage p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      g ∈ s'.A ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  have extend_pow :
      ∀ n : ℕ, ∀ t : UlmStage p (G := G) (H := H),
        p ^ n • g ∈ t.A →
        ∃ (t' : UlmStage p (G := G) (H := H))
          (hAA : t.A ≤ t'.A) (_hBB : t.B ≤ t'.B),
          g ∈ t'.A ∧
          ∀ a : t.A, (t'.e ⟨a, hAA a.prop⟩ : H) = t.e a := by
    intro n
    induction n with
    | zero =>
        intro t hpow
        have hgA : g ∈ t.A := by simpa using hpow
        exact ⟨t, le_rfl, le_rfl, hgA, fun _ ↦ rfl⟩
    | succ n ih =>
        intro t hpow
        let y : G := p ^ n • g
        have hpyA : p • y ∈ t.A := by
          simpa [y, pow_succ, mul_smul, Nat.mul_comm] using hpow
        obtain ⟨t₁, hAA₁, hBB₁, hy₁, hext₁⟩ :=
          kaplansky_extend_one p hG hinv t y hpyA
        obtain ⟨t₂, hAA₂, hBB₂, hg₂, hext₂⟩ :=
          ih t₁ hy₁
        exact ⟨t₂, hAA₁.trans hAA₂, hBB₁.trans hBB₂, hg₂,
          fun a ↦ (hext₂ ⟨a, hAA₁ a.prop⟩).trans (hext₁ a)⟩
  obtain ⟨n, hn⟩ := hG.primary g
  exact extend_pow n s (by simp [hn])
