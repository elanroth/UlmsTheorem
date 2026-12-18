/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.SetTheory.Ordinal.Arithmetic
import Ulm.PGroups.Subgroups

/-!
# The Ulm filtration `p^α G`

For an abelian group `G`, a prime `p` and an ordinal `α`, the Ulm subgroup `p^α G`
(also written `G_α`) is defined by transfinite recursion:
`p^0 G = G`, `p^(α+1) G = p (p^α G)`, and `p^λ G = ⋂_{β<λ} p^β G` for a limit `λ`.
This file sets up the filtration and its basic properties.

## Main definitions

* `ulmSubgroup p α`: the Ulm subgroup `p^α G`.

## Main statements

* `ulmSubgroup_zero`, `ulmSubgroup_succ`, `ulmSubgroup_limit`: the three recursion equations.
* `ulmSubgroup_antitone`: `p^β G ≤ p^α G` whenever `α ≤ β`.
* `ulmSubgroup_nat`: at a natural number `n`, `p^n G` agrees with `pPow p n`.
* `mem_ulmSubgroup_add_nat_iff`: `x ∈ p^(α+n) G` iff `x = p^n y` for some `y ∈ p^α G`.
* `map_ulmSubgroup_le`: a homomorphism `φ : G → H` maps `p^α G` into `p^α H`.

## References

* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11.
* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954.
-/

open Ordinal

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Ulm subgroup `p^α G`, by transfinite recursion: `p^0 G = G`,
`p^(α+1) G = {p x | x ∈ p^α G}`, and `p^λ G = ⋂_{β<λ} p^β G` for a limit ordinal `λ`. -/
noncomputable def ulmSubgroup {G : Type*} [AddCommGroup G] (α : Ordinal) :
    AddSubgroup G :=
  α.limitRecOn
    ⊤
    (fun _β Hβ ↦ pImage p Hβ)
    (fun o _ho IH ↦ ⨅ (β : Ordinal) (_ : β < o), IH β ‹_›)

section UlmSubgroupLemmas

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G]

/-- `p^0 G = G`. -/
@[simp] lemma ulmSubgroup_zero : ulmSubgroup p (0 : Ordinal) (G := G) = ⊤ := by
  rw [ulmSubgroup, Ordinal.limitRecOn_zero]

/-- `p^(α+1) G = p (p^α G)`. -/
lemma ulmSubgroup_succ (α : Ordinal) :
    ulmSubgroup p (Order.succ α) (G := G) = pImage p (ulmSubgroup p α) := by
  rw [Order.succ_eq_add_one, ulmSubgroup, Ordinal.limitRecOn_add_one, ulmSubgroup]

/-- `p^λ G = ⋂_{β<λ} p^β G` for a limit ordinal `λ`. -/
lemma ulmSubgroup_limit (o : Ordinal) (ho : Order.IsSuccLimit o) :
    ulmSubgroup p o (G := G) = ⨅ (β : Ordinal) (_ : β < o), ulmSubgroup p β := by
  unfold ulmSubgroup
  simpa using
    (Ordinal.limitRecOn_limit o
      (⊤ : AddSubgroup G)
      (fun _β Hβ ↦ pImage p Hβ)
      (fun o _ho IH ↦ ⨅ (β : Ordinal) (_ : β < o), IH β ‹_›)
      ho)

@[simp] lemma mem_ulmSubgroup_succ_iff (α : Ordinal) (x : G) :
    x ∈ ulmSubgroup p (Order.succ α) (G := G) ↔
      ∃ y ∈ ulmSubgroup p α (G := G), p • y = x := by
  rw [ulmSubgroup_succ, mem_pImage]

lemma mem_ulmSubgroup_limit_iff {o : Ordinal} (ho : Order.IsSuccLimit o) (x : G) :
    x ∈ ulmSubgroup p o (G := G) ↔ ∀ β < o, x ∈ ulmSubgroup p β := by
  rw [ulmSubgroup_limit (p := p) (G := G) o ho]
  simp only [AddSubgroup.mem_iInf]

/-- The Ulm filtration is decreasing: `p^β G ≤ p^α G` whenever `α ≤ β`. -/
lemma ulmSubgroup_antitone : Antitone (fun α ↦ ulmSubgroup p α (G := G)) := by
  suffices h : ∀ β α, α ≤ β → ulmSubgroup p β (G := G) ≤ ulmSubgroup p α from
    fun α β hαβ ↦ h β α hαβ
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
      intro α hα
      rw [le_antisymm hα bot_le]
  | add_one β ih =>
      intro α hα
      rcases hα.lt_or_eq with hlt | rfl
      · refine le_trans ?_ (ih α (Order.le_of_lt_add_one hlt))
        rw [← Order.succ_eq_add_one, ulmSubgroup_succ]
        rintro _ ⟨y, hy, rfl⟩
        exact (ulmSubgroup p β).nsmul_mem hy p
      · exact le_rfl
  | limit o ho IH =>
      intro α hα
      rcases hα.lt_or_eq with hlt | rfl
      · rw [ulmSubgroup_limit p o ho]
        exact iInf₂_le α hlt
      · exact le_rfl

/-- At a natural number `n` the Ulm subgroup is `p^n G = {p^n x | x ∈ G}`. -/
lemma ulmSubgroup_nat (n : ℕ) : ulmSubgroup p (n : Ordinal) (G := G) = pPow p n := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, ulmSubgroup_zero, pPow_zero_eq]
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : Ordinal) = Order.succ (n : Ordinal) by simp,
        ulmSubgroup_succ, ih, pImage_pPow]

lemma mem_ulmSubgroup_nat_iff (n : ℕ) (x : G) :
    x ∈ ulmSubgroup p (n : Ordinal) (G := G) ↔ ∃ y : G, p ^ n • y = x := by
  rw [ulmSubgroup_nat, pPow_mem_iff]

/-- Finitely many steps past `α`: `x ∈ p^(α+n) G` iff `x = p^n y` for some `y ∈ p^α G`. -/
lemma mem_ulmSubgroup_add_nat_iff (α : Ordinal) (n : ℕ) (x : G) :
    x ∈ ulmSubgroup p (α + n) (G := G) ↔
      ∃ y ∈ ulmSubgroup p α (G := G), p ^ n • y = x := by
  induction n generalizing x with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.cast_add_one, ← add_assoc, ← Order.succ_eq_add_one, mem_ulmSubgroup_succ_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := (ih z).1 hz
        exact ⟨y, hy, by rw [smul_smul, ← pow_succ']⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨p ^ n • y, (ih _).2 ⟨y, hy, rfl⟩, by rw [smul_smul, ← pow_succ']⟩

/-- `p^(α+n) G = p^n (p^α G)`, as sets. -/
lemma ulmSubgroup_add_nat (α : Ordinal) (n : ℕ) :
    ulmSubgroup p (α + n) (G := G) =
      { x | ∃ y ∈ ulmSubgroup p α (G := G), p ^ n • y = x } := by
  ext x
  exact mem_ulmSubgroup_add_nat_iff (p := p) (G := G) α n x

/-- Homomorphisms do not lower Ulm height: `φ` maps `p^α G` into `p^α H` for every `α`. -/
lemma map_ulmSubgroup_le {H : Type*} [AddCommGroup H] (φ : G →+ H) (α : Ordinal) :
    (ulmSubgroup p α (G := G)).map φ ≤ ulmSubgroup p α (G := H) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
      simp
  | add_one α ih =>
      rw [← Order.succ_eq_add_one]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (mem_ulmSubgroup_succ_iff p α x).1 hx
      exact (mem_ulmSubgroup_succ_iff p α _).2 ⟨φ z, ih ⟨z, hz, rfl⟩, by simp⟩
  | limit o ho IH =>
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_ulmSubgroup_limit_iff p ho]
      exact fun β hβ ↦ IH β hβ ⟨x, (mem_ulmSubgroup_limit_iff p ho x).1 hx β hβ, rfl⟩

/-- Translating by a multiple of an element of `p^β G` does not change
membership in `p^β G`. -/
lemma add_zsmul_mem_iff_of_mem {β : Ordinal.{0}} {x c : G}
    (hx : x ∈ ulmSubgroup p β (G := G)) (n : ℤ) :
    c + n • x ∈ ulmSubgroup p β (G := G) ↔ c ∈ ulmSubgroup p β (G := G) :=
  (ulmSubgroup p β (G := G)).add_mem_cancel_right ((ulmSubgroup p β (G := G)).zsmul_mem hx n)

end UlmSubgroupLemmas
