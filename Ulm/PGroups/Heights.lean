/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Cases
import Ulm.PGroups.UlmSubgroups

/-!
# Reduced `p`-groups and finite heights

This file defines the class of groups that Ulm's theorem classifies, the reduced abelian
`p`-groups, together with the weaker and stronger conditions around it, and the finite
`p`-height of an element with its ultrametric inequality.

## Main definitions

* `IsPrimaryPGroup p G`: every element of `G` has `p`-power order.
* `IsPReduced p G`: the Ulm filtration reaches `0`, i.e. `p^α G = 0` for some ordinal `α`.
* `IsReducedPGroup p G`: `G` is a reduced abelian `p`-group (both of the above).
* `IsPSeparable p G`: `G` has no nonzero element of infinite height, i.e. `p^ω G = 0`.
* `pHeight p x`: the `p`-height of `x`, a value in `ℕ∞`.

## Main statements

* `isPSeparable_iff_iInf`: `G` is separable iff `⋂_n p^n G = 0`.
* `pHeight_ge_iff`: `n ≤ h(x)` iff `x ∈ p^n G`.
* `pHeight_add_ge_min`: `min (h(x), h(y)) ≤ h(x + y)`.
* `pHeight_add_eq_min_of_ne`: equality holds when `h(x) ≠ h(y)`.

## References

* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11.
-/

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Primary, reduced, and separable groups -/

/-- `G` is `p`-primary if every element is killed by some power of `p`.

This hypothesis is logically independent of reducedness. It keeps torsion-free groups
such as `ℤ`, whose `p`-socle is trivial, out of Ulm's theorem. -/
def IsPrimaryPGroup (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, ∃ n : ℕ, p ^ n • x = 0

/-- The `p`-Ulm filtration of `G` is reduced if it eventually reaches zero: `p^α G = 0`
for some ordinal `α`.

For the countable `p`-primary groups classified below, this says that `G` has no nonzero
divisible subgroup, since the subgroup at which the filtration stabilizes is the largest
divisible subgroup. It does *not* require `p^ω G = 0`: reduced groups may contain
elements of infinite height and have any countable Ulm length. -/
def IsPReduced (G : Type*) [AddCommGroup G] : Prop :=
  ∃ α : Ordinal.{0}, ulmSubgroup p α (G := G) = ⊥

/-- `G` is a reduced abelian `p`-group: it is `p`-primary and has no nonzero divisible
subgroup. These are the groups classified by Ulm's theorem. -/
structure IsReducedPGroup (G : Type*) [AddCommGroup G] : Prop where
  primary : IsPrimaryPGroup p G
  reduced : IsPReduced p G

/-- `G` is `p`-separable if it has no nonzero element of infinite `p`-height, that is,
`p^ω G = 0`. This is strictly stronger than being reduced. -/
def IsPSeparable (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, (∀ n : ℕ, ∃ y : G, p ^ n • y = x) → x = 0

section ReducedLemmas

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G]

/-- `G` is `p`-separable iff `⋂_n p^n G = 0`. -/
lemma isPSeparable_iff_iInf :
    IsPSeparable p G ↔ (⨅ n : ℕ, pPow p (G := G) n) = ⊥ := by
  simp [IsPSeparable, AddSubgroup.eq_bot_iff_forall, AddSubgroup.mem_iInf]

end ReducedLemmas

/-! ### `p`-height -/

/-- The `p`-height of `x`: `⊤` if `x = 0`, and otherwise the supremum of the natural
numbers `n` with `x ∈ p^n G`. A nonzero element of infinite height also has height `⊤`;
the ordinal-valued height that separates such elements is `ulmHeight`. -/
noncomputable def pHeight {G : Type*} [AddCommGroup G] (x : G) : ℕ∞ :=
  letI : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then ⊤ else sSup (WithTop.some '' {n : ℕ | ∃ y : G, p ^ n • y = x})

section HeightLemmas

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G]

@[simp] lemma pHeight_zero : pHeight p (0 : G) = ⊤ := by
  simp only [pHeight, ite_true]

/-- `x` has height at least `n` iff `x` is a `p^n`-multiple. -/
lemma pHeight_ge_iff (x : G) (n : ℕ) :
    (n : ℕ∞) ≤ pHeight p x ↔ ∃ y : G, p ^ n • y = x := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun _ ↦ ⟨0, smul_zero _⟩, fun _ ↦ by simp⟩
  simp only [pHeight, hx, ↓reduceIte]
  cases n with
  | zero => exact ⟨fun _ ↦ ⟨x, by simp⟩, fun _ ↦ by simp⟩
  | succ m =>
      rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top m), lt_sSup_iff]
      constructor
      · rintro ⟨_, ⟨k, ⟨y, rfl⟩, rfl⟩, hmk⟩
        have hmk : m + 1 ≤ k := WithTop.coe_lt_coe.mp hmk
        exact ⟨p ^ (k - (m + 1)) • y, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmk]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨m + 1, ⟨y, rfl⟩, rfl⟩, WithTop.coe_lt_coe.mpr m.lt_succ_self⟩

lemma pHeight_ge_iff_mem (x : G) (n : ℕ) :
    (n : ℕ∞) ≤ pHeight p x ↔ x ∈ pPow p n := by
  rw [pHeight_ge_iff, pPow_mem_iff]

lemma pHeight_add_ge (x y : G) (n : ℕ)
    (hx : (n : ℕ∞) ≤ pHeight p x) (hy : (n : ℕ∞) ≤ pHeight p y) :
    (n : ℕ∞) ≤ pHeight p (x + y) := by
  rw [pHeight_ge_iff] at *
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [smul_add, ha, hb]⟩

/-- The ultrametric inequality for heights: `min (h(x), h(y)) ≤ h(x + y)`. -/
lemma pHeight_add_ge_min (x y : G) :
    min (pHeight p x) (pHeight p y) ≤ pHeight p (x + y) :=
  ENat.forall_natCast_le_iff_le.mp fun n hn ↦ pHeight_add_ge p x y n
    (hn.trans (min_le_left _ _)) (hn.trans (min_le_right _ _))

/- Negation does not lower height (so in fact `h(-y) = h(y)`). -/
private lemma pHeight_le_pHeight_neg (y : G) : pHeight p y ≤ pHeight p (-y) :=
  ENat.forall_natCast_le_iff_le.mp fun n hn ↦ by
    obtain ⟨z, rfl⟩ := (pHeight_ge_iff p y n).1 hn
    exact (pHeight_ge_iff p _ n).2 ⟨-z, smul_neg _ _⟩

/-- If `x` and `y` have different heights, then `h(x + y) = min (h(x), h(y))`. -/
lemma pHeight_add_eq_min_of_ne (x y : G) (h : pHeight p x ≠ pHeight p y) :
    pHeight p (x + y) = min (pHeight p x) (pHeight p y) := by
  wlog hlt : pHeight p x < pHeight p y generalizing x y
  · rw [add_comm, min_comm]
    exact this y x h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)
  -- `x = (x + y) + (-y)` and `h(-y) > h(x)`, so `h(x + y) > h(x)` is impossible
  have hle : pHeight p (x + y) ≤ pHeight p x := by
    by_contra! hgt
    have := pHeight_add_ge_min p (x + y) (-y)
    rw [add_neg_cancel_right] at this
    exact this.not_gt (lt_min hgt (hlt.trans_le (pHeight_le_pHeight_neg p y)))
  exact le_antisymm (le_min hle (hle.trans hlt.le)) (pHeight_add_ge_min p x y)

end HeightLemmas
