/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Ulm.PGroups.UlmInvariants

/-!
# Isomorphic groups have the same Ulm invariants

This file proves the easy direction of Ulm's theorem. An isomorphism `φ : G ≃ H` carries
`p^α G` onto `p^α H` and `P_α(G)` onto `P_α(H)` for every ordinal `α`, so it induces an
isomorphism `P_α(G) / P_{α+1}(G) ≃ P_α(H) / P_{α+1}(H)`, and the Ulm invariants agree.

## Main definitions

* `ulmQuotient_mapIso`: the isomorphism of Ulm quotients induced by `φ`.

## Main statements

* `ulmSubgroup_map_iso`: `φ (p^α G) = p^α H`.
* `pSocleAt_map_iso`: `φ (P_α(G)) = P_α(H)`.
* `ulmInvariant_iso_invariant`: `f_α(G) = f_α(H)` for every `α`.
-/

open Cardinal Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
/-- An isomorphism `φ : G ≃ H` carries `p^α G` onto `p^α H`. -/
lemma ulmSubgroup_map_iso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (α : Ordinal) :
    (ulmSubgroup p α (G := G)).map φ.toAddMonoidHom = ulmSubgroup p α (G := H) := by
  refine le_antisymm (map_ulmSubgroup_le p φ.toAddMonoidHom α) fun y hy ↦ ?_
  exact ⟨φ.symm y, map_ulmSubgroup_le p φ.symm.toAddMonoidHom α ⟨y, hy, rfl⟩, by simp⟩

omit hp in
/-- An isomorphism `φ : G ≃ H` carries `P_α(G)` onto `P_α(H)`. -/
lemma pSocleAt_map_iso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (α : Ordinal) :
    (pSocleAt p α (G := G)).map φ.toAddMonoidHom = pSocleAt p α (G := H) := by
  ext y
  rw [AddSubgroup.mem_map_equiv, mem_pSocleAt, mem_pSocleAt, ← ulmSubgroup_map_iso p φ α,
    AddSubgroup.mem_map_equiv, ← map_nsmul, AddEquiv.map_eq_zero_iff]

private noncomputable def pSocleAtIso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (α : Ordinal) : pSocleAt p α (G := G) ≃+ pSocleAt p α (G := H) where
  toFun x := ⟨φ x, by
    rw [← pSocleAt_map_iso (p := p) φ α]
    exact ⟨x, x.prop, rfl⟩⟩
  invFun y := ⟨φ.symm y, by
    rw [← AddSubgroup.mem_map_equiv, pSocleAt_map_iso (p := p) φ α]
    exact y.prop⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp

/-- An isomorphism `φ : G ≃ H` induces `P_α(G) / P_{α+1}(G) ≃ P_α(H) / P_{α+1}(H)`. -/
noncomputable def ulmQuotient_mapIso {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (α : Ordinal) :
    ulmQuotient p α (G := G) ≃+ ulmQuotient p α (G := H) := by
  let e := pSocleAtIso p φ α
  let Dg : AddSubgroup (pSocleAt p α (G := G)) := pSocleAt_succ_subgroupOf p α
  let Dh : AddSubgroup (pSocleAt p α (G := H)) := pSocleAt_succ_subgroupOf p α
  have hf : Dg ≤ AddSubgroup.comap e.toAddMonoidHom Dh := by
    intro x hx
    change (φ (x : G) : H) ∈ pSocleAt p (Order.succ α) (G := H)
    rw [← pSocleAt_map_iso (p := p) φ (Order.succ α)]
    exact ⟨x, hx, rfl⟩
  have hg : Dh ≤ AddSubgroup.comap e.symm.toAddMonoidHom Dg := by
    intro y hy
    change (φ.symm (y : H) : G) ∈ pSocleAt p (Order.succ α) (G := G)
    have hy' : (y : H) ∈ (pSocleAt p (Order.succ α) (G := G)).map φ.toAddMonoidHom := by
      rw [pSocleAt_map_iso (p := p) φ (Order.succ α)]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    have : x = φ.symm y := by
      apply φ.injective
      simpa using hxy
    simpa [this] using hx
  let f : ulmQuotient p α (G := G) →+ ulmQuotient p α (G := H) :=
    QuotientAddGroup.map Dg Dh e.toAddMonoidHom hf
  let g : ulmQuotient p α (G := H) →+ ulmQuotient p α (G := G) :=
    QuotientAddGroup.map Dh Dg e.symm.toAddMonoidHom hg
  exact f.toAddEquiv g
    (by
      ext q
      refine Quotient.inductionOn q ?_
      intro x
      change g (f (QuotientAddGroup.mk' Dg x)) = QuotientAddGroup.mk' Dg x
      dsimp [f, g]
      change (QuotientAddGroup.map Dh Dg e.symm.toAddMonoidHom hg)
          ((QuotientAddGroup.map Dg Dh e.toAddMonoidHom hf) (QuotientAddGroup.mk' Dg x)) =
        QuotientAddGroup.mk' Dg x
      rw [QuotientAddGroup.map_mk']
      change (QuotientAddGroup.map Dh Dg e.symm.toAddMonoidHom hg) (QuotientAddGroup.mk' Dh (e x)) =
        QuotientAddGroup.mk' Dg x
      rw [QuotientAddGroup.map_mk']
      change QuotientAddGroup.mk' Dg (e.symm (e x)) = QuotientAddGroup.mk' Dg x
      simp [e])
    (by
      ext q
      refine Quotient.inductionOn q ?_
      intro y
      change f (g (QuotientAddGroup.mk' Dh y)) = QuotientAddGroup.mk' Dh y
      dsimp [f, g]
      change (QuotientAddGroup.map Dg Dh e.toAddMonoidHom hf)
          ((QuotientAddGroup.map Dh Dg e.symm.toAddMonoidHom hg) (QuotientAddGroup.mk' Dh y)) =
        QuotientAddGroup.mk' Dh y
      rw [QuotientAddGroup.map_mk']
      change (QuotientAddGroup.map Dg Dh e.toAddMonoidHom hf) (QuotientAddGroup.mk' Dg (e.symm y)) =
        QuotientAddGroup.mk' Dh y
      rw [QuotientAddGroup.map_mk']
      change QuotientAddGroup.mk' Dh (e (e.symm y)) = QuotientAddGroup.mk' Dh y
      simp [e])

/-- Isomorphic groups have the same Ulm invariants: `f_α(G) = f_α(H)` for every `α`. -/
theorem ulmInvariant_iso_invariant {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (α : Ordinal) :
    ulmInvariant p α (G := G) = ulmInvariant p α (G := H) := by
  let e := ulmQuotient_mapIso p φ α
  have hlin : ∀ (c : ZMod p) (x : ulmQuotient p α (G := G)), e (c • x) = c • e x := by
    intro c x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    simpa only [Nat.cast_smul_eq_nsmul] using map_nsmul e n x
  exact rank_eq_of_equiv_equiv (fun c : ZMod p ↦ c) e (by simp) hlin
