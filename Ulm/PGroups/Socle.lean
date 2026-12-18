/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Ulm.PGroups.Heights

/-!
# The socle and its filtration

The `p`-socle of an abelian group `G` is `G[p] = {x ∈ G | p x = 0}`, and its filtration by
the Ulm subgroups is `P_α = G[p] ∩ p^α G`. Each `P_α` is a vector space over `ℤ/p`, and so
is the quotient `P_α / P_{α+1}`, whose dimension is the Ulm invariant of
`Ulm.PGroups.UlmInvariants`.

## Main definitions

* `pSocle p`: the socle `G[p]`.
* `pSocleAt p α`: the filtered socle `P_α = G[p] ∩ p^α G`.
* `pSocleAt_succ_subgroupOf p α`: `P_{α+1}` as a subgroup of `P_α`.
* The `ℤ/p`-module structures on `G[p]`, on `P_α`, and on `P_α / P_{α+1}`.

## Main statements

* `pSocleAt_zero`: `P_0 = G[p]`.
* `pSocleAt_antitone`: `P_β ≤ P_α` whenever `α ≤ β`.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954.
-/

open Ordinal

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-socle `G[p] = {x ∈ G | p x = 0}`, the elements of order dividing `p`. -/
def pSocle {G : Type*} [AddCommGroup G] : AddSubgroup G where
  carrier   := {x | p • x = 0}
  zero_mem' := by simp
  add_mem'  := by
    rintro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb, add_zero]
  neg_mem'  := by
    rintro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

section SocleLemmas

variable {G : Type*} [AddCommGroup G]

omit hp in
@[simp] lemma mem_pSocle (x : G) : x ∈ pSocle p (G := G) ↔ p • x = 0 := Iff.rfl

/-- The filtered socle `P_α = G[p] ∩ p^α G`: the elements of order dividing `p` and
height at least `α`. -/
noncomputable def pSocleAt (α : Ordinal) : AddSubgroup G :=
  pSocle p ⊓ ulmSubgroup p α

omit hp in
@[simp] lemma mem_pSocleAt (α : Ordinal) (x : G) :
    x ∈ pSocleAt p α (G := G) ↔ p • x = 0 ∧ x ∈ ulmSubgroup p α := Iff.rfl

omit hp in
lemma pSocleAt_zero : pSocleAt p (0 : Ordinal) (G := G) = pSocle p := by
  simp [pSocleAt, ulmSubgroup_zero]

omit hp in
/-- The filtered socle is decreasing: `P_β ≤ P_α` whenever `α ≤ β`. -/
lemma pSocleAt_antitone : Antitone (fun α ↦ pSocleAt p α (G := G)) := fun _ _ h ↦
  inf_le_inf_left _ (ulmSubgroup_antitone p h)

omit hp in
lemma pSocleAt_succ_le (α : Ordinal) :
    pSocleAt p (Order.succ α) (G := G) ≤ pSocleAt p α :=
  pSocleAt_antitone p (Order.le_succ α)

omit hp in
lemma pSocleAt_le_pSocle (α : Ordinal) :
    pSocleAt p α (G := G) ≤ pSocle p :=
  inf_le_left

/-- The socle `G[p]` is a vector space over `ℤ/p`. -/
noncomputable instance pSocle_ZMod_module :
    Module (ZMod p) (pSocle p (G := G)) := by
  classical
  refine AddCommGroup.zmodModule (n := p) (G := pSocle p (G := G)) ?_
  intro x
  have hx : p • (x : G) = 0 := (mem_pSocle p (x : G)).1 x.property
  ext
  simp [hx]

/-- Each filtered socle `P_α` is a vector space over `ℤ/p`. -/
noncomputable instance pSocleAt_ZMod_module (α : Ordinal) :
    Module (ZMod p) (pSocleAt p α (G := G)) := by
  classical
  refine AddCommGroup.zmodModule (n := p) (G := pSocleAt p α (G := G)) ?_
  intro x
  have hx : p • (x : G) = 0 := (mem_pSocleAt p α (x : G)).1 x.property |>.1
  ext
  simp [hx]

/-- `P_{α+1}`, viewed as a subgroup of `P_α`. -/
noncomputable def pSocleAt_succ_subgroupOf (α : Ordinal) :
    AddSubgroup (pSocleAt p α (G := G)) :=
  (pSocleAt p (Order.succ α) (G := G)).comap
    (AddSubgroup.subtype (pSocleAt p α))

/-- The quotient `P_α / P_{α+1}` is a vector space over `ℤ/p`. -/
noncomputable instance pSocleAt_quot_module (α : Ordinal) :
    Module (ZMod p) ((pSocleAt p α (G := G)) ⧸ pSocleAt_succ_subgroupOf p α) := by
  classical
  refine QuotientAddGroup.zmodModule (n := p)
    (G := pSocleAt p α (G := G)) (H := pSocleAt_succ_subgroupOf p α) ?_
  intro x
  have hx' : p • (x : G) = 0 := (mem_pSocleAt p α (x : G)).1 x.property |>.1
  have hx : p • x = 0 := by
    ext
    simp [hx']
  simp [hx]

end SocleLemmas
