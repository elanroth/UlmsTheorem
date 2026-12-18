/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Ulm.Theorem

/-!
# Ulm's theorem separates `ℤ/4 ⊕ ℤ/4` from `ℤ/2 ⊕ ℤ/8`

This file checks that `ulm_theorem` has real content by deriving from it a fact known
independently: `ℤ/4 ⊕ ℤ/4` and `ℤ/2 ⊕ ℤ/8` are not isomorphic. The two groups have the same
order (16), the same number of cyclic summands (2) and the same socle dimension (2), so an
Ulm invariant that had collapsed to one of these, or that ignored its group argument or was
off by one in `α`, could not tell them apart. The file computes `f_0 = 0` for `ℤ/4 ⊕ ℤ/4`
(its socle `{0, 2}²` equals `2G`, so `P_0 = P_1`) and `f_0 ≠ 0` for `ℤ/2 ⊕ ℤ/8` (the socle
element `(1, 0)` is not in `2G`), and then `ulm_theorem` rules out an isomorphism.

For a finite direct sum of cyclic `p`-groups, `f_n` is the number of summands of order
`p^(n+1)`, so the full invariants are `0, 2, 0, …` and `1, 0, 1, …`; see E. A. Walker,
*Ulm's theorem for totally projective groups*, Proc. Amer. Math. Soc. 37 (1973), 387–392.

## References

* L. Fuchs, *Abelian Groups*, Pergamon, 1960, Section 39, for non-isomorphic uncountable
  groups with the same Ulm invariants, which is why `ulm_theorem` assumes countability.
-/

namespace UlmDifferentialRegression

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Witnesses

private lemma reduced_44 : IsReducedPGroup 2 (ZMod 4 × ZMod 4) where
  primary := fun x ↦ ⟨2, by revert x; decide⟩
  reduced := by
    refine ⟨((2 : ℕ) : Ordinal), ?_⟩
    rw [ulmSubgroup_nat]
    ext x
    simp only [pPow, AddSubgroup.mem_mk, Set.mem_ofPred_eq, AddSubgroup.mem_bot,
      AddSubsemigroup.mem_mk, AddSubmonoid.mem_mk]
    constructor
    · rintro ⟨y, rfl⟩; revert y; decide
    · rintro rfl; exact ⟨0, by decide⟩

private lemma reduced_28 : IsReducedPGroup 2 (ZMod 2 × ZMod 8) where
  primary := fun x ↦ ⟨3, by revert x; decide⟩
  reduced := by
    refine ⟨((3 : ℕ) : Ordinal), ?_⟩
    rw [ulmSubgroup_nat]
    ext x
    simp only [pPow, AddSubgroup.mem_mk, Set.mem_ofPred_eq, AddSubgroup.mem_bot,
      AddSubsemigroup.mem_mk, AddSubmonoid.mem_mk]
    constructor
    · rintro ⟨y, rfl⟩; revert y; decide
    · rintro rfl; exact ⟨0, by decide⟩

end Witnesses

/-- `f(0) = 0` for `Z/4 + Z/4`: its socle is exactly `2G`. -/
theorem ulm_44_zero : ulmInvariant 2 (0 : Ordinal) (G := ZMod 4 × ZMod 4) = 0 := by
  have hsub : pSocleAt 2 (0 : Ordinal) (G := ZMod 4 × ZMod 4)
      ≤ pSocleAt 2 (Order.succ (0 : Ordinal)) (G := ZMod 4 × ZMod 4) := by
    intro x hx
    rw [mem_pSocleAt] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 : Order.succ (0 : Ordinal) = ((1 : ℕ) : Ordinal) := by simp
    rw [h1, ulmSubgroup_nat]
    obtain ⟨hp, -⟩ := hx
    simp only [pPow, AddSubgroup.mem_mk, Set.mem_ofPred_eq, AddSubsemigroup.mem_mk,
      AddSubmonoid.mem_mk]
    revert hp
    revert x
    decide
  have htop : ulmDenSubmodule 2 (0 : Ordinal) (G := ZMod 4 × ZMod 4) = ⊤ := by
    ext y
    simp only [Submodule.mem_top, iff_true]
    exact hsub y.2
  have hss : Subsingleton (ulmQuotient 2 (0 : Ordinal) (G := ZMod 4 × ZMod 4)) := by
    rw [ulmQuotient, htop]
    infer_instance
  rw [ulmInvariant]
  exact rank_zero_iff.mpr hss

/-- `f(0) != 0` for `Z/2 + Z/8`: `(1,0)` is a socle element outside `2G`. -/
theorem ulm_28_ne_zero : ulmInvariant 2 (0 : Ordinal) (G := ZMod 2 × ZMod 8) ≠ 0 := by
  have hmem : ((1 : ZMod 2), (0 : ZMod 8)) ∈ pSocleAt 2 (0 : Ordinal) (G := ZMod 2 × ZMod 8) := by
    rw [mem_pSocleAt]
    refine ⟨by decide, ?_⟩
    simp [ulmSubgroup_zero]
  set x : pSocleAt 2 (0 : Ordinal) (G := ZMod 2 × ZMod 8) := ⟨_, hmem⟩ with hx
  have hnot : x ∉ ulmDenSubmodule 2 (0 : Ordinal) (G := ZMod 2 × ZMod 8) := by
    intro hcon
    have : ((1 : ZMod 2), (0 : ZMod 8))
        ∈ pSocleAt 2 (Order.succ (0 : Ordinal)) (G := ZMod 2 × ZMod 8) := hcon
    rw [mem_pSocleAt] at this
    obtain ⟨-, hin⟩ := this
    have h1 : Order.succ (0 : Ordinal) = ((1 : ℕ) : Ordinal) := by simp
    rw [h1, ulmSubgroup_nat] at hin
    simp only [pPow, AddSubgroup.mem_mk, Set.mem_ofPred_eq, AddSubsemigroup.mem_mk,
      AddSubmonoid.mem_mk] at hin
    revert hin
    decide
  have : Nontrivial (ulmQuotient 2 (0 : Ordinal) (G := ZMod 2 × ZMod 8)) := by
    refine ⟨Submodule.Quotient.mk x, 0, ?_⟩
    simpa [Submodule.Quotient.mk_eq_zero] using hnot
  rw [ulmInvariant]
  exact ne_of_gt rank_pos

/-- **The differential test.** `ulm_theorem` says these two groups are isomorphic
iff their Ulm invariants agree everywhere. They disagree at 0, so the theorem
forbids an isomorphism — and independently, no isomorphism exists. -/
theorem no_iso_44_28 : ¬ Nonempty ((ZMod 4 × ZMod 4) ≃+ (ZMod 2 × ZMod 8)) := by
  intro hiso
  have hall := (ulm_theorem 2 reduced_44 reduced_28).1 hiso
  have h0 := hall 0
  rw [ulm_44_zero] at h0
  exact ulm_28_ne_zero h0.symm

end UlmDifferentialRegression
