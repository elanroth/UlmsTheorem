/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs
import Ulm.Extension

/-!
# The back-and-forth construction

This file proves the hard direction of Ulm's theorem: two countable reduced abelian
`p`-groups with the same Ulm invariants are isomorphic.

The proof is a back-and-forth argument over finite partial isomorphisms. A stage is a
height-preserving isomorphism `e : A ≃ B` between finite subgroups `A ≤ G` and `B ≤ H`.
Enumerate `G` and `H`; at step `n`, extend the stage so that its domain contains the
`n`-th element of `G` (forth) and its range contains the `n`-th element of `H` (back). The
union of the resulting chain is an isomorphism `G ≃ H`. Kaplansky's extension lemma
(`kaplansky_extend`, in `Ulm.Extension`) supplies the forth step from the equality of
Ulm invariants; applied to the inverse stage it supplies the back step.

## Main definitions

* `BFIsoStep p`: a stage of the construction, a finite height-preserving partial
  isomorphism from `G` to `H`.

## Main statements

* `iso_of_ulmInvariant_eq_of_backAndForth`: for countable `G` and `H`, if every stage
  extends forth and back, then `G ≃ H`.
* `iso_of_ulmInvariant_eq`: countable reduced abelian `p`-groups with the same Ulm
  invariants are isomorphic.

## References

* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954, Theorem 14.
-/

open Ordinal

universe u

variable (p : ℕ) [hp : Fact p.Prime]
variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]

/-! ### The chain of stages and its union -/

/-- A stage of the back-and-forth construction: a height-preserving isomorphism between
finite subgroups `A ≤ G` and `B ≤ H` (the structure `UlmStage`). -/
abbrev BFIsoStep := UlmStage p (G := G) (H := H)

/-- The initial empty stage. -/
private def BFIsoStep.init : BFIsoStep p (G := G) (H := H) where
  A    := ⊥
  B    := ⊥
  hAfinite := by
    rw [show ((⊥ : AddSubgroup G) : Set G) = {0} by ext; simp]
    exact Set.finite_singleton 0
  hBfinite := by
    rw [show ((⊥ : AddSubgroup H) : Set H) = {0} by ext; simp]
    exact Set.finite_singleton 0
  e    := {
    toFun    := fun a ↦ ⟨0, AddSubgroup.zero_mem _⟩
    invFun   := fun b ↦ ⟨0, AddSubgroup.zero_mem _⟩
    left_inv := fun a ↦ Subtype.ext (by simp [AddSubgroup.mem_bot.mp a.prop])
    right_inv:= fun b ↦ Subtype.ext (by simp [AddSubgroup.mem_bot.mp b.prop])
    map_add' := fun a b ↦ by
      simp }
  hφ   := by
    intro a α
    have ha : (a : G) = 0 := AddSubgroup.mem_bot.mp a.prop
    constructor <;> intro h <;> simp [ha]

section Chain

/-! Throughout this section `hforth` and `hback` say that every stage extends to cover
any given element of `G` (forth) or of `H` (back), agreeing with the old stage. -/

variable
    (hforth : ∀ s : BFIsoStep p (G := G) (H := H), ∀ g : G,
        ∃ (s' : BFIsoStep p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          g ∈ s'.A ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (hback : ∀ s : BFIsoStep p (G := G) (H := H), ∀ h : H,
        ∃ (s' : BFIsoStep p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          h ∈ s'.B ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)

omit hp in
include hforth hback in
/-- One forth step followed by one back step. -/
private lemma bf_forth_back
    (s : BFIsoStep p (G := G) (H := H)) (g : G) (h : H) :
    ∃ (s' : BFIsoStep p (G := G) (H := H)) (hle : s.A ≤ s'.A),
      s.B ≤ s'.B ∧ g ∈ s'.A ∧ h ∈ s'.B ∧
      ∀ a : s.A, (s'.e ⟨a.val, hle a.prop⟩ : H) = s.e a := by
  obtain ⟨s₁, h₁, h₂, hg₁, h₃⟩ := hforth s g
  obtain ⟨s₂, h₄, h₅, hh₂, h₆⟩ := hback s₁ h
  exact ⟨s₂, h₁.trans h₄, h₂.trans h₅, h₄ hg₁, hh₂,
         fun a ↦ by simpa [h₃ a] using h₆ ⟨a, h₁ a.2⟩⟩

/-- The chain of stages: stage `n + 1` extends stage `n` and contains the `n`-th elements
`enumG n ∈ G` and `enumH n ∈ H`. -/
private noncomputable def bf_chain
    (enumG : ℕ → G) (enumH : ℕ → H) : ℕ → BFIsoStep p (G := G) (H := H)
  | 0     => BFIsoStep.init p
  | n + 1 => (bf_forth_back p hforth hback
                (bf_chain enumG enumH n) (enumG n) (enumH n)).choose

omit hp in
/-- Key monotonicity and coverage properties of consecutive chain steps. -/
private lemma bf_chain_step_props
    (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    let c := bf_chain p hforth hback enumG enumH
    ∃ (hle : (c n).A ≤ (c (n+1)).A),
      (c n).B ≤ (c (n+1)).B ∧ enumG n ∈ (c (n+1)).A ∧ enumH n ∈ (c (n+1)).B ∧
      ∀ a : (c n).A, ((c (n+1)).e ⟨a.val, hle a.prop⟩ : H) = (c n).e a :=
  (bf_forth_back p hforth hback
    (bf_chain p hforth hback enumG enumH n) (enumG n) (enumH n)).choose_spec

omit hp in
/-- The A-subgroups of the chain are monotone. -/
private lemma bf_chain_A_le
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n) :
    (bf_chain p hforth hback enumG enumH m).A ≤
      (bf_chain p hforth hback enumG enumH n).A := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
      obtain ⟨hle, -⟩ := bf_chain_step_props p hforth hback enumG enumH k
      exact ih.trans hle

omit hp in
/-- Stage `n + 1` contains `enumG n`. -/
private lemma bf_chain_enumG_mem (enumG : ℕ → G) (enumH : ℕ → H) (n : ℕ) :
    enumG n ∈ (bf_chain p hforth hback enumG enumH (n + 1)).A :=
  (bf_chain_step_props p hforth hback enumG enumH n).choose_spec.2.1

omit hp in
/-- The partial isomorphisms are compatible across chain stages. -/
private lemma bf_chain_compat
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n)
    (a : (bf_chain p hforth hback enumG enumH m).A) :
    ((bf_chain p hforth hback enumG enumH n).e
      ⟨a.val, bf_chain_A_le p hforth hback enumG enumH hmn a.prop⟩ : H) =
    (bf_chain p hforth hback enumG enumH m).e a := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
      obtain ⟨_, -, -, -, h⟩ := bf_chain_step_props p hforth hback enumG enumH k
      exact h ⟨a, bf_chain_A_le p hforth hback enumG enumH hmk a.2⟩ ▸ ih

omit hp in
/-- The B-subgroups of the chain are monotone. -/
private lemma bf_chain_B_le
    (enumG : ℕ → G) (enumH : ℕ → H) {m n : ℕ} (hmn : m ≤ n) :
    (bf_chain p hforth hback enumG enumH m).B ≤
      (bf_chain p hforth hback enumG enumH n).B := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
      exact ih.trans (bf_chain_step_props p hforth hback enumG enumH k).choose_spec.1

/-- The union of the chain: `g = enumG n` is sent to its image under stage `n + 1`. -/
private noncomputable def bf_limit_map
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) (g : G) : H :=
  let n     := (hG_surj g).choose
  let c     := bf_chain p hforth hback enumG enumH
  let props := bf_chain_step_props p hforth hback enumG enumH n
  c (n + 1) |>.e ⟨g, by rw [← (hG_surj g).choose_spec]; exact props.choose_spec.2.1⟩

omit hp in
/-- The union map agrees with every stage whose domain contains `g`. -/
private lemma bf_limit_map_eq_at
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g : G) (n : ℕ) (hg : g ∈ (bf_chain p hforth hback enumG enumH n).A) :
    bf_limit_map p hforth hback enumG hG_surj enumH g =
      ((bf_chain p hforth hback enumG enumH n).e ⟨g, hg⟩ : H) := by
  by_cases h : n ≤ (hG_surj g).choose + 1
  · have := bf_chain_compat p hforth hback enumG enumH h ⟨g, hg⟩; aesop
  · have hmem : g ∈ (bf_chain p hforth hback enumG enumH ((hG_surj g).choose + 1)).A := by
      simpa [(hG_surj g).choose_spec] using
        bf_chain_enumG_mem p hforth hback enumG enumH (hG_surj g).choose
    exact (bf_chain_compat p hforth hback enumG enumH
        (show (hG_surj g).choose + 1 ≤ n by omega) ⟨g, hmem⟩).symm

omit hp in
/-- The limit map is additive. -/
private lemma bf_limit_map_add
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H)
    (g₁ g₂ : G) :
    bf_limit_map p hforth hback enumG hG_surj enumH (g₁ + g₂) =
    bf_limit_map p hforth hback enumG hG_surj enumH g₁ +
    bf_limit_map p hforth hback enumG hG_surj enumH g₂ := by
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hg₁ : enumG n₁ ∈ (bf_chain p hforth hback enumG enumH N).A :=
    bf_chain_A_le p hforth hback enumG enumH (by omega) (bf_chain_enumG_mem p hforth hback _ _ n₁)
  have hg₂ : enumG n₂ ∈ (bf_chain p hforth hback enumG enumH N).A :=
    bf_chain_A_le p hforth hback enumG enumH (by omega) (bf_chain_enumG_mem p hforth hback _ _ n₂)
  rw [bf_limit_map_eq_at p hforth hback enumG hG_surj enumH _ N hg₁,
    bf_limit_map_eq_at p hforth hback enumG hG_surj enumH _ N hg₂,
    bf_limit_map_eq_at p hforth hback enumG hG_surj enumH _ N (add_mem hg₁ hg₂)]
  exact congrArg Subtype.val ((bf_chain p hforth hback enumG enumH N).e.map_add ⟨_, hg₁⟩ ⟨_, hg₂⟩)

omit hp in
/-- The limit map is injective. -/
private lemma bf_limit_map_injective
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG) (enumH : ℕ → H) :
    Function.Injective (bf_limit_map p hforth hback enumG hG_surj enumH) := by
  intro g₁ g₂ h_eq
  obtain ⟨n₁, rfl⟩ := hG_surj g₁
  obtain ⟨n₂, rfl⟩ := hG_surj g₂
  set N := max n₁ n₂ + 1
  have hN₁ : enumG n₁ ∈ (bf_chain p hforth hback enumG enumH N).A :=
    bf_chain_A_le p hforth hback enumG enumH (by omega) (bf_chain_enumG_mem p hforth hback _ _ n₁)
  have hN₂ : enumG n₂ ∈ (bf_chain p hforth hback enumG enumH N).A :=
    bf_chain_A_le p hforth hback enumG enumH (by omega) (bf_chain_enumG_mem p hforth hback _ _ n₂)
  have h_eq_N :
      ((bf_chain p hforth hback enumG enumH N).e ⟨_, hN₁⟩ : H) =
      ((bf_chain p hforth hback enumG enumH N).e ⟨_, hN₂⟩ : H) := by
    rw [← bf_limit_map_eq_at p hforth hback enumG hG_surj enumH _ N hN₁,
        ← bf_limit_map_eq_at p hforth hback enumG hG_surj enumH _ N hN₂, h_eq]
  exact congrArg Subtype.val
    ((bf_chain p hforth hback enumG enumH N).e.injective (Subtype.ext h_eq_N))

omit hp in
/-- The limit map is surjective. -/
private lemma bf_limit_map_surjective
    (enumG : ℕ → G) (hG_surj : Function.Surjective enumG)
    (enumH : ℕ → H) (hH_surj : Function.Surjective enumH) :
    Function.Surjective (bf_limit_map p hforth hback enumG hG_surj enumH) := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h ∈ (bf_chain p hforth hback enumG enumH n).B := by
    obtain ⟨n, rfl⟩ := hH_surj h
    exact ⟨n + 1, by
      simpa using (bf_chain_step_props p hforth hback enumG enumH n).choose_spec.2.2.1⟩
  let a := (bf_chain p hforth hback enumG enumH n).e.symm ⟨h, hn⟩
  use a.val
  have ha : (bf_chain p hforth hback enumG enumH n).e a = ⟨h, hn⟩ := by simp [a]
  rw [bf_limit_map_eq_at p hforth hback enumG hG_surj enumH a.val n a.prop]
  exact congrArg Subtype.val ha

end Chain

omit hp in
/-- **Back-and-forth.** Let `G` and `H` be countable. If every stage extends to cover any
given element of `G` (forth) and any given element of `H` (back), then `G ≃ H`. -/
lemma iso_of_ulmInvariant_eq_of_backAndForth
    [Countable G] [Countable H]
    (hforth : ∀ s : BFIsoStep p (G := G) (H := H), ∀ g : G,
        ∃ (s' : BFIsoStep p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          g ∈ s'.A ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a)
    (hback : ∀ s : BFIsoStep p (G := G) (H := H), ∀ h : H,
        ∃ (s' : BFIsoStep p (G := G) (H := H)) (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
          h ∈ s'.B ∧ ∀ a : s.A, (s'.e ⟨a.val, hAA a.prop⟩ : H) = s.e a) :
    Nonempty (G ≃+ H) := by
  obtain ⟨enumG, hG_surj⟩ := exists_surjective_nat G
  obtain ⟨enumH, hH_surj⟩ := exists_surjective_nat H
  have h_bij : Function.Bijective (bf_limit_map p hforth hback enumG hG_surj enumH) :=
    ⟨bf_limit_map_injective p hforth hback enumG hG_surj enumH,
     bf_limit_map_surjective p hforth hback enumG hG_surj enumH hH_surj⟩
  exact ⟨{ Equiv.ofBijective _ h_bij with
             map_add' := fun x y ↦ by
               simpa using bf_limit_map_add p hforth hback enumG hG_surj enumH x y }⟩

/-- The back step: apply Kaplansky's extension lemma to the inverse stage `H → G`, which
needs `H` reduced and the invariants in the other order. -/
private lemma kaplansky_extend_back
    (hH : IsReducedPGroup p H)
    (hinv : ∀ β : Ordinal.{0},
      ulmInvariant p β (G := G) = ulmInvariant p β (G := H))
    (s : BFIsoStep p (G := G) (H := H)) (h : H) :
    ∃ (s' : BFIsoStep p (G := G) (H := H))
      (hAA : s.A ≤ s'.A) (_hBB : s.B ≤ s'.B),
      h ∈ s'.B ∧
      ∀ a : s.A, (s'.e ⟨a, hAA a.prop⟩ : H) = s.e a := by
  obtain ⟨t, hBB, hAA, hh, hcomp⟩ :=
    kaplansky_extend (p := p) hH (fun β ↦ (hinv β).symm) s.symm h
  refine ⟨t.symm, hAA, hBB, hh, fun a ↦ ?_⟩
  -- `t` sends `s a` back to `a`, so `t⁻¹` sends `a` to `s a`
  have ht : t.e ⟨s.e a, hBB (s.e a).prop⟩ = ⟨a, hAA a.prop⟩ :=
    Subtype.ext ((hcomp (s.e a)).trans (congrArg Subtype.val (s.e.symm_apply_apply a)))
  exact congrArg Subtype.val (t.e.symm_apply_eq.2 ht.symm)

/-- **Hard direction of Ulm's theorem.** Countable reduced abelian `p`-groups with the same
Ulm invariants are isomorphic. Kaplansky's extension lemma gives the forth and back steps,
and the back-and-forth construction assembles them into an isomorphism. -/
lemma iso_of_ulmInvariant_eq
    [Countable G] [Countable H]
    (hG : IsReducedPGroup p G)
    (hH : IsReducedPGroup p H)
    (hinv : ∀ α : Ordinal.{0},
      ulmInvariant p α (G := G) = ulmInvariant p α (G := H)) :
    Nonempty (G ≃+ H) := by
  apply iso_of_ulmInvariant_eq_of_backAndForth (p := p)
  · exact fun s g ↦ kaplansky_extend (p := p) hG hinv s g
  · exact fun s h ↦ kaplansky_extend_back (p := p) hH hinv s h
