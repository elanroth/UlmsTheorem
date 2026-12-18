/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Prime.Defs

/-!
# The subgroups `p^n G` and `p H`

For an abelian group `G` and a prime `p`, this file defines the subgroup `p^n G` of
`p^n`-multiples for `n : ℕ`, and for a subgroup `H ≤ G` the subgroup `p H` of
`p`-multiples of elements of `H`. These are the two operations from which the
transfinite Ulm filtration `p^α G` is built in `Ulm.PGroups.UlmSubgroups`.

## Main definitions

* `pPow p n`: the subgroup `p^n G = {p^n x | x ∈ G}`.
* `pImage p H`: the subgroup `p H = {p y | y ∈ H}`.

## Main statements

* `pPow_antitone`: `p^n G` decreases as `n` grows.
* `pImage_pPow`: `p (p^n G) = p^(n+1) G`.

## Implementation notes

Groups are additive, so `p^n x` is written `p ^ n • x`.
-/

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The subgroups `p^n G` -/

/-- The subgroup `p^n G = {p^n x | x ∈ G}` of `p^n`-multiples. -/
def pPow {G : Type*} [AddCommGroup G] (n : ℕ) : AddSubgroup G where
  carrier   := {x | ∃ y : G, p ^ n • y = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem'  := by
    rintro a b ⟨ya, rfl⟩ ⟨yb, rfl⟩
    exact ⟨ya + yb, smul_add (p ^ n) ya yb⟩
  neg_mem'  := by
    rintro a ⟨y, rfl⟩
    exact ⟨-y, smul_neg (p ^ n) y⟩

section PowLemmas

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G]

@[simp] lemma pPow_mem_iff (x : G) (n : ℕ) :
    x ∈ pPow p n ↔ ∃ y : G, p ^ n • y = x := Iff.rfl

lemma pPow_zero_eq : pPow p 0 (G := G) = ⊤ := by
  ext x
  simp

lemma pPow_succ_le (n : ℕ) : pPow p (n + 1) ≤ pPow p (G := G) n := by
  intro x ⟨y, hy⟩
  exact ⟨p • y, by rw [← hy, pow_succ, mul_smul]⟩

/-- The subgroups `p^n G` form a decreasing chain `G = p^0 G ≥ p G ≥ p^2 G ≥ ⋯`. -/
lemma pPow_antitone : Antitone (fun n ↦ pPow p n (G := G)) :=
  antitone_nat_of_succ_le (pPow_succ_le p)

/-- `p^(n+1) G` is the set of `p`-multiples of elements of `p^n G`. -/
lemma pPow_succ_eq (n : ℕ) :
    (pPow p (G := G) (n + 1) : Set G) = {x | ∃ y ∈ pPow p (G := G) n, p • y = x} := by
  ext x
  simp only [pPow_mem_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨p ^ n • y, ⟨y, rfl⟩, by rw [smul_smul, ← pow_succ']⟩
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, by rw [smul_smul, ← pow_succ']⟩

end PowLemmas

/-! ### The subgroup `p H` -/

/-- For a subgroup `H ≤ G`, the subgroup `p H = {p y | y ∈ H}` of `G`. -/
def pImage {G : Type*} [AddCommGroup G] (H : AddSubgroup G) : AddSubgroup G where
  carrier   := {x | ∃ y ∈ H, p • y = x}
  zero_mem' := ⟨0, H.zero_mem, by simp⟩
  add_mem'  := by
    rintro a b ⟨ya, hya, rfl⟩ ⟨yb, hyb, rfl⟩
    exact ⟨ya + yb, H.add_mem hya hyb, smul_add p ya yb⟩
  neg_mem'  := by
    rintro a ⟨y, hy, rfl⟩
    exact ⟨-y, H.neg_mem hy, smul_neg p y⟩

section PImageLemmas

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G]

@[simp] lemma mem_pImage (H : AddSubgroup G) (x : G) :
    x ∈ pImage p H ↔ ∃ y ∈ H, p • y = x := Iff.rfl

/-- `p (p^n G) = p^(n+1) G`. -/
lemma pImage_pPow (n : ℕ) :
    pImage p (pPow p n (G := G)) = pPow p (n + 1) :=
  SetLike.coe_injective (pPow_succ_eq p n).symm

end PImageLemmas
