/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Ulm.Invariance
import Ulm.PGroups.Socle

/-!
# Ordinal heights, purity and height-preserving maps

This file collects the notions about single elements and subgroups that Kaplansky's
extension argument uses. The (ordinal) Ulm height of `x ∈ G` is the largest `α` with
`x ∈ p^α G`, or `∞` when `x` lies in every `p^α G`. An element `x` is proper with respect
to a subgroup `S` when no element of the coset `x + S` has larger height. A map is height
preserving when it preserves membership in every `p^α G`.

## Main definitions

* `ulmHeight p x`: the Ulm height of `x`, in `WithTop Ordinal`.
* `IsProper p S x`: `x` has the largest height in its coset `x + S`.
* `IsHeightPreserving p φ`, `IsHeightPresOn p φ`: `φ` preserves membership in every
  `p^α G`, for a homomorphism of groups or of subgroups.
* `pOrder p x`: the least `n` with `p^n x = 0`, in `ℕ∞`.
* `IsPure p A`: `A ∩ p^n G = p^n A` for every `n`.
* `IsIsotype p A`: `A ∩ p^α G = p^α A` for every ordinal `α`.

## Main statements

* `mem_ulmSubgroup_iff_le_ulmHeight`: `x ∈ p^γ G` iff `γ ≤ h(x)`.
* `exists_ulmHeight_eq_of_ne_zero`: in a reduced `p`-group every nonzero element has an
  ordinal height `α`, with `x ∈ p^α G` and `x ∉ p^(α+1) G`.
* `isProper_iff_forall_not_mem_succ`: for `x` of height exactly `α`, `x` is proper with
  respect to `S` iff no element of `x + S` lies in `p^(α+1) G`.
* `mem_ulmSubgroup_zsmul_iff`: in a `p`-primary group, multiplication by an integer prime
  to `p` preserves height.
* `IsHeightPreserving.injective`: on a reduced group, a height-preserving map is injective.

## References

* L. Fuchs, *Abelian Groups*, Springer, 2015, Chapter 11.
* I. Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954.
-/

open Ordinal

universe u

variable (p : ℕ)
variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]

/-- The Ulm height `h(x)`: the supremum of the ordinals `α` with `x ∈ p^α G`. It is `⊤`
for `x = 0`, and also for a nonzero `x` lying in every `p^α G` (which happens only when `G`
is not reduced). -/
noncomputable def ulmHeight (x : G) : WithTop Ordinal.{0} :=
  ⨆ (α : Ordinal.{0}) (_ : x ∈ ulmSubgroup p α (G := G)), (α : WithTop Ordinal.{0})

/-- `x` is proper with respect to `S` when its height is maximal in the coset `x + S`:
`h(x + s) ≤ h(x)` for every `s ∈ S`. -/
def IsProper (S : AddSubgroup G) (x : G) : Prop :=
  ∀ s : S, ulmHeight p x ≥ ulmHeight p (x + s)

/-- If `y` lies in every `p^α G` that contains `x`, then `h(x) ≤ h(y)`. -/
lemma ulmHeight_le_of_mem_imp (x y : G)
    (h : ∀ α : Ordinal.{0},
      x ∈ ulmSubgroup p α (G := G) → y ∈ ulmSubgroup p α (G := G)) :
    ulmHeight p x ≤ ulmHeight p y :=
  iSup₂_le fun α hx ↦ le_iSup_of_le α (le_iSup_of_le (h α hx) le_rfl)

/-- If `x ∈ p^α G` then `α ≤ h(x)`. -/
lemma coe_le_ulmHeight_of_mem (x : G) (α : Ordinal.{0})
    (hx : x ∈ ulmSubgroup p α (G := G)) :
    (α : WithTop Ordinal.{0}) ≤ ulmHeight p x :=
  le_iSup_of_le α (le_iSup_of_le hx le_rfl)

/-- If `x ∉ p^(α+1) G` then `h(x) ≤ α`.

Unlike `ulmHeight_eq_of_mem_not_mem_succ`, this does not assume `x ∈ p^α G`; it is the
form used when properness rules out a higher element of a coset. -/
lemma ulmHeight_le_of_not_mem_succ [Fact p.Prime] (x : G) (α : Ordinal.{0})
    (hxs : x ∉ ulmSubgroup p (Order.succ α) (G := G)) :
    ulmHeight p x ≤ (α : WithTop Ordinal.{0}) :=
  iSup₂_le fun β hxβ ↦ WithTop.coe_le_coe.mpr (by
    by_contra hβα
    exact hxs (ulmSubgroup_antitone p (Order.succ_le_iff.mpr (lt_of_not_ge hβα)) hxβ))

/-- The converse of `coe_le_ulmHeight_of_mem`: if `γ ≤ h(x)` then `x ∈ p^γ G`.

So the supremum defining `ulmHeight` is attained, and `γ ≤ h(x)` and `x ∈ p^γ G` are
interchangeable. The proof is by induction on `γ`: at `0` the filtration is all of `G`;
at a successor `δ + 1`, `x ∉ p^(δ+1) G` would give `h(x) ≤ δ`; at a limit, the inductive
hypothesis gives membership at every smaller level, which is the intersection defining
`p^γ G`. -/
theorem mem_ulmSubgroup_of_le_ulmHeight [Fact p.Prime] (x : G) (γ : Ordinal.{0})
    (h : (γ : WithTop Ordinal.{0}) ≤ ulmHeight p x) :
    x ∈ ulmSubgroup p γ (G := G) := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp
  | add_one δ _ih =>
      by_contra hx
      have hle : ulmHeight p x ≤ (δ : WithTop Ordinal.{0}) :=
        ulmHeight_le_of_not_mem_succ p x δ hx
      have : ((Order.succ δ : Ordinal.{0}) : WithTop Ordinal.{0})
          ≤ (δ : WithTop Ordinal.{0}) := le_trans h hle
      exact absurd (WithTop.coe_le_coe.mp this) (not_le_of_gt (Order.lt_succ δ))
  | limit δ hlim ih =>
      rw [mem_ulmSubgroup_limit_iff (p := p) (G := G) hlim]
      intro β hβ
      refine ih β hβ (le_trans ?_ h)
      exact WithTop.coe_le_coe.mpr (le_of_lt hβ)

/-- `x ∈ p^γ G` iff `γ ≤ h(x)`. -/
theorem mem_ulmSubgroup_iff_le_ulmHeight [Fact p.Prime] (x : G) (γ : Ordinal.{0}) :
    x ∈ ulmSubgroup p γ (G := G) ↔ (γ : WithTop Ordinal.{0}) ≤ ulmHeight p x :=
  ⟨coe_le_ulmHeight_of_mem p x γ, mem_ulmSubgroup_of_le_ulmHeight p x γ⟩

/-- An element of `p^α G` outside `p^(α+1) G` has height exactly `α`. -/
lemma ulmHeight_eq_of_mem_not_mem_succ [Fact p.Prime] (x : G) (α : Ordinal.{0})
    (hx : x ∈ ulmSubgroup p α (G := G))
    (hxs : x ∉ ulmSubgroup p (Order.succ α) (G := G)) :
    ulmHeight p x = (α : WithTop Ordinal.{0}) :=
  le_antisymm (ulmHeight_le_of_not_mem_succ p x α hxs) (coe_le_ulmHeight_of_mem p x α hx)

/-- For `x` of height exactly `α`, `x` is proper with respect to `S` iff no element of
the coset `x + S` lies in `p^(α+1) G`.

This is the form in which the extension argument both proves and uses properness. -/
lemma isProper_iff_forall_not_mem_succ [Fact p.Prime] (S : AddSubgroup G) {x : G}
    {α : Ordinal.{0}} (hx : x ∈ ulmSubgroup p α (G := G))
    (hxs : x ∉ ulmSubgroup p (Order.succ α) (G := G)) :
    IsProper p S x ↔ ∀ c : S, x + (c : G) ∉ ulmSubgroup p (Order.succ α) (G := G) := by
  have hheight := ulmHeight_eq_of_mem_not_mem_succ p x α hx hxs
  constructor
  · exact fun hproper c hc ↦ absurd
      (((coe_le_ulmHeight_of_mem p _ _ hc).trans (hproper c)).trans_eq hheight)
      (not_le_of_gt (WithTop.coe_lt_coe.mpr (Order.lt_succ α)))
  · intro h c
    show ulmHeight p (x + (c : G)) ≤ ulmHeight p x
    rw [hheight]
    exact ulmHeight_le_of_not_mem_succ p (x + (c : G)) α (h c)

/-- In a reduced `p`-group every nonzero element `x` has an ordinal height: there is `α`
with `x ∈ p^α G` and `x ∉ p^(α+1) G`.

Reducedness gives a level of the filtration that misses `x`. The least such level is
neither `0` nor a limit, so it is a successor `α + 1`, and minimality puts `x` in
`p^α G`. -/
lemma exists_ulmHeight_eq_of_ne_zero [Fact p.Prime]
    (hG : IsReducedPGroup p G) {x : G} (hx0 : x ≠ 0) :
    ∃ α : Ordinal.{0},
      x ∈ ulmSubgroup p α (G := G) ∧
      x ∉ ulmSubgroup p (Order.succ α) (G := G) := by
  obtain ⟨γ, hγ⟩ := hG.reduced
  have hxγ : x ∉ ulmSubgroup p γ (G := G) := by
    rw [hγ]
    simpa using hx0
  obtain ⟨δ, hδmin⟩ :=
    exists_minimal_of_wellFoundedLT
      (fun β : Ordinal.{0} ↦ x ∉ ulmSubgroup p β (G := G)) ⟨γ, hxγ⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with hδ0 | ⟨α, rfl⟩ | hδlim
  · subst δ
    exact False.elim (hδmin.1 (by simp))
  · refine ⟨α, ?_, hδmin.1⟩
    by_contra hxα
    exact hδmin.not_prop_of_lt (Order.lt_succ α) hxα
  · have hnotall :
        ¬ ∀ β < δ, x ∈ ulmSubgroup p β (G := G) := by
      simpa [mem_ulmSubgroup_limit_iff p hδlim x] using hδmin.1
    push Not at hnotall
    obtain ⟨β, hβδ, hxβ⟩ := hnotall
    exact False.elim (hδmin.not_prop_of_lt hβδ hxβ)

/-- `φ : G → H` is height preserving: `x ∈ p^α G ↔ φ x ∈ p^α H` for every `x` and `α`. -/
def IsHeightPreserving (φ : G →+ H) : Prop :=
  ∀ (x : G) (α : Ordinal.{0}),
    x ∈ ulmSubgroup p α (G := G) ↔ φ x ∈ ulmSubgroup p α (G := H)

/-- A homomorphism `φ : A → B` between subgroups `A ≤ G` and `B ≤ H` is height preserving
when heights are computed in the ambient groups: `a ∈ p^α G ↔ φ a ∈ p^α H`. -/
def IsHeightPresOn {A : AddSubgroup G} {B : AddSubgroup H} (φ : A →+ B) : Prop :=
  ∀ (a : A) (α : Ordinal.{0}),
    (a : G) ∈ ulmSubgroup p α (G := G) ↔ (φ a : H) ∈ ulmSubgroup p α (G := H)

/-- The `p`-order of `x`: the least `n` with `p^n x = 0`, or `⊤` if there is none (so
`x` has order `p^(pOrder p x)` when this is finite). -/
noncomputable def pOrder (x : G) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : p ^ n • x = 0), (n : ℕ∞)

@[simp] lemma pOrder_zero : pOrder p (0 : G) = 0 :=
  le_antisymm (iInf_le_of_le 0 <| iInf_le_of_le (by simp) le_rfl) bot_le

/-- `p^n x = 0` iff `pOrder p x ≤ n`. -/
lemma smul_eq_zero_iff_le_pOrder (x : G) (n : ℕ) :
    p ^ n • x = 0 ↔ pOrder p x ≤ n := by
  refine ⟨fun hx ↦ iInf₂_le n hx, fun h ↦ ?_⟩
  unfold pOrder at h
  -- the infimum is attained at some `m ≤ n` with `p^m x = 0`
  obtain ⟨m, hm⟩ := iInf_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 n.lt_succ_self))
  obtain ⟨hm0, hmn⟩ := iInf_lt_iff.1 hm
  rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hmn)), pow_add, mul_smul,
    hm0, smul_zero]

/-- Killing `p • x` at level `n` kills `x` at level `n + 1`. -/
lemma pOrder_le_succ_of_smul_p_le {x : G} {n : ℕ} (h : pOrder p (p • x) ≤ n) :
    pOrder p x ≤ n + 1 :=
  (smul_eq_zero_iff_le_pOrder (p := p) (x := x) (n + 1)).1 <| by
    simpa [pow_succ, mul_smul] using
      (smul_eq_zero_iff_le_pOrder (p := p) (x := p • x) n).2 h

/-- The converse: killing `x` at level `n + 1` kills `p • x` at level `n`. -/
lemma smul_p_pOrder_le_of_le_succ {x : G} {n : ℕ} (h : pOrder p x ≤ n + 1) :
    pOrder p (p • x) ≤ n :=
  (smul_eq_zero_iff_le_pOrder (p := p) (x := p • x) n).1 <| by
    simpa [pow_succ, mul_smul] using
      (smul_eq_zero_iff_le_pOrder (p := p) (x := x) (n + 1)).2 h

/-- Multiplying by `p` lowers the `p`-order by one. -/
lemma pOrder_smul_p (x : G) (hx : 0 < pOrder p x) :
    pOrder p (p • x) = pOrder p x - 1 := by
  cases hox : pOrder p x using ENat.recTopCoe with
  | top =>
      simpa [hox] using show pOrder p (p • x) = ⊤ from by
        by_contra hy
        rcases WithTop.ne_top_iff_exists.mp hy with ⟨n, hn⟩
        have hxle : pOrder p x ≤ n + 1 :=
          pOrder_le_succ_of_smul_p_le p (by rw [← hn]; exact le_rfl)
        rw [hox] at hxle
        exact (WithTop.not_top_le_coe (n + 1) hxle).elim
  | coe n =>
      cases n with
      | zero =>
          simp [hox] at hx
      | succ n =>
          have hupper : pOrder p (p • x) ≤ n :=
            smul_p_pOrder_le_of_le_succ p (by simp [hox])
          cases n with
          | zero =>
              exact le_antisymm hupper bot_le
          | succ m =>
              apply le_antisymm hupper
              by_contra hlow
              have hlt : pOrder p (p • x) < m + 1 := lt_of_not_ge hlow
              have hle : pOrder p (p • x) ≤ m := by
                simpa [Nat.succ_eq_add_one] using
                  (ENat.lt_natCast_add_one_iff (m := pOrder p (p • x)) (n := m)).1 hlt
              have hxle : pOrder p x ≤ m + 1 := pOrder_le_succ_of_smul_p_le p hle
              rw [hox] at hxle
              exact (not_le_of_gt <| by
                simpa using
                  (ENat.lt_natCast_add_one_iff (m := (m : ℕ∞)) (n := m)).2 le_rfl) hxle |>.elim

/-- A nonzero element has positive `p`-order. -/
lemma pOrder_pos_of_ne_zero (x : G) (hx : x ≠ 0) :
    0 < pOrder p x :=
  pos_iff_ne_zero.2 fun h ↦ hx <| by
    simpa using (smul_eq_zero_iff_le_pOrder p x 0).2 (by simp [h])

/-- `A ≤ G` is `p`-pure if an element of `A` that is a `p^n`-multiple in `G` is already a
`p^n`-multiple in `A`: `A ∩ p^n G = p^n A` for every `n`. -/
def IsPure (A : AddSubgroup G) : Prop :=
  ∀ (n : ℕ) (x : A), (x : G) ∈ pPow p n (G := G) → x ∈ pPow p n (G := A)

/-- `A ≤ G` is isotype if its own Ulm filtration is the restriction of that of `G`:
`A ∩ p^α G = p^α A` for every ordinal `α`. This is stronger than purity (the case
`α < ω`), and it says exactly that heights computed in `A` and in `G` agree. -/
def IsIsotype (A : AddSubgroup G) : Prop :=
  ∀ (x : A) (α : Ordinal.{0}),
    (x : G) ∈ ulmSubgroup p α (G := G) ↔ x ∈ ulmSubgroup p α (G := A)

/-- The zero subgroup is pure. -/
lemma IsPure_bot : IsPure p (⊥ : AddSubgroup G) :=
  fun _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- `G` is pure in itself. -/
lemma IsPure_top : IsPure p (⊤ : AddSubgroup G) := fun _ _ hx ↦ by
  obtain ⟨y, hy⟩ := hx
  exact ⟨⟨y, by simp⟩, Subtype.ext hy⟩

/-- An isotype subgroup is pure. -/
lemma IsIsotype.isPure [Fact p.Prime] {A : AddSubgroup G} (hA : IsIsotype p A) :
    IsPure p A := by
  intro n x hx
  rw [← ulmSubgroup_nat (p := p) (G := G) n] at hx
  rw [← ulmSubgroup_nat (p := p) (G := A) n]
  exact (hA x n).mp hx

/-- The height of `x ∈ A` computed in `A` is at most its height computed in `G`. -/
lemma ulmHeight_subgroup_le_ambient [Fact p.Prime] {A : AddSubgroup G} (x : A) :
    ulmHeight p x (G := A) ≤ ulmHeight p (x : G) :=
  iSup₂_le fun α hx ↦ le_iSup_of_le α <| le_iSup_of_le
    (map_ulmSubgroup_le (p := p) (φ := A.subtype) α ⟨x, hx, rfl⟩) le_rfl

/-- In an isotype subgroup, heights computed in `A` and in `G` agree. -/
lemma IsIsotype.ulmHeight_eq {A : AddSubgroup G} (hA : IsIsotype p A) (x : A) :
    ulmHeight p (x : G) = ulmHeight p x (G := A) :=
  le_antisymm
    (iSup₂_le fun α hx ↦ le_iSup_of_le α <| le_iSup_of_le ((hA x α).mp hx) le_rfl)
    (iSup₂_le fun α hx ↦ le_iSup_of_le α <| le_iSup_of_le ((hA x α).mpr hx) le_rfl)

/-- A height-preserving homomorphism out of a reduced `p`-group is injective: a nonzero
element of the kernel would have height `⊤`. -/
lemma IsHeightPreserving.injective [Fact p.Prime] (hred : IsReducedPGroup p G)
    {φ : G →+ H} (hφ : IsHeightPreserving p φ) :
    Function.Injective φ := by
  intro x y hxy
  rcases hred.reduced with ⟨α, hα⟩
  have hmem : x - y ∈ ulmSubgroup p α (G := G) :=
    (hφ (x - y) α).mpr (by simp [hxy])
  rw [hα] at hmem
  exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hmem)

/-- A height-preserving homomorphism between subgroups of a reduced `p`-group is
injective. -/
lemma IsHeightPresOn.injective [Fact p.Prime] (hred : IsReducedPGroup p G)
    {A : AddSubgroup G} {B : AddSubgroup H} {φ : A →+ B} (hφ : IsHeightPresOn p φ) :
    Function.Injective φ := by
  intro x y hxy
  apply Subtype.ext
  rcases hred.reduced with ⟨α, hα⟩
  have hmem : (((x - y : A) : A) : G) ∈ ulmSubgroup p α (G := G) :=
    (hφ (x - y) α).mpr (by simp [hxy])
  rw [hα] at hmem
  exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp hmem)

/-- If `a ∈ S` and `b ∉ S` then `a + b ∉ S`. -/
lemma not_mem_of_mem_of_not_mem_add {S : AddSubgroup G} {a b : G}
    (ha : a ∈ S) (hb : b ∉ S) : a + b ∉ S :=
  fun hab ↦ hb (by simpa using S.sub_mem hab ha)

/- If `p ∤ n` and `p^k u = 0`, then `u` is an integer multiple of `n u` (Bezout gives
`a n + b p^k = 1`, so `u = a (n u)`); hence any subgroup containing `n u` contains `u`. -/
private lemma mem_of_zsmul_mem_of_pow_smul_eq_zero [Fact p.Prime] (K : AddSubgroup G)
    {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) {u : G} {k : ℕ} (hk : p ^ k • u = 0) (h : n • u ∈ K) :
    u ∈ K := by
  have hcop : IsCoprime n ((p : ℤ) ^ k) := by
    refine (Int.isCoprime_iff_gcd_eq_one.mpr ?_).pow_right
    show n.natAbs.gcd p = 1
    rw [Nat.gcd_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (fun h ↦ hn (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 h)))
  obtain ⟨a, b, hab⟩ := hcop
  have hk' : ((p : ℤ) ^ k) • u = 0 := by rw [← Int.natCast_pow, natCast_zsmul, hk]
  have hu : a • (n • u) = u := by
    calc a • (n • u) = (a * n + b * (p : ℤ) ^ k) • u := by
          rw [add_zsmul, mul_zsmul, mul_zsmul, hk', smul_zero, add_zero]
      _ = u := by rw [hab, one_zsmul]
  exact hu ▸ K.zsmul_mem h a

/-- **Multiplication by an integer prime to `p` preserves the filtration.**

In a `p`-primary group every element has `p`-power order, so an integer `n` prime to `p`
acts invertibly: Bezout gives `a n + b p^k = 1` with `p^k u = 0`, whence `u = a (n u)`.
So `n u ∈ p^β G` iff `u ∈ p^β G`.

This extends `mem_ulmSubgroup_zsmul_iff_of_pSocle` from the socle to all of `G`, which the
one-element extension step needs: the new element there is in the socle, but the elements
`b + r x` that must be checked are not. -/
lemma mem_ulmSubgroup_zsmul_iff [Fact p.Prime] (hprim : IsPrimaryPGroup p G)
    {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (u : G) (β : Ordinal.{0}) :
    n • u ∈ ulmSubgroup p β (G := G) ↔ u ∈ ulmSubgroup p β (G := G) :=
  ⟨mem_of_zsmul_mem_of_pow_smul_eq_zero p _ hn (hprim u).choose_spec,
    fun hmem ↦ (ulmSubgroup p β).zsmul_mem hmem n⟩

/-- Multiplication by an integer prime to `p` preserves Ulm height in a `p`-primary
group. -/
lemma ulmHeight_zsmul [Fact p.Prime] (hprim : IsPrimaryPGroup p G)
    {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (u : G) :
    ulmHeight p (n • u) = ulmHeight p u :=
  le_antisymm
    (ulmHeight_le_of_mem_imp p _ _ fun γ h ↦ (mem_ulmSubgroup_zsmul_iff p hprim hn u γ).mp h)
    (ulmHeight_le_of_mem_imp p _ _ fun γ h ↦ (mem_ulmSubgroup_zsmul_iff p hprim hn u γ).mpr h)

/-- For `g` in the socle (`p g = 0`) and an integer `n` prime to `p`,
`n g ∈ p^β G` iff `g ∈ p^β G`. This needs no primary hypothesis on `G`. -/
lemma mem_ulmSubgroup_zsmul_iff_of_pSocle [Fact p.Prime] {g : G}
    (hpg : p • g = 0) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (β : Ordinal) :
    n • g ∈ ulmSubgroup p β (G := G) ↔ g ∈ ulmSubgroup p β (G := G) :=
  ⟨mem_of_zsmul_mem_of_pow_smul_eq_zero p _ hn (k := 1) (by rwa [pow_one]),
    fun hmem ↦ (ulmSubgroup p β (G := G)).zsmul_mem hmem n⟩

/-- A height-preserving map `φ : G → H` carries a pure subgroup to a pure subgroup. -/
lemma IsPure.map_of_heightPres [Fact p.Prime] {A : AddSubgroup G} (hA : IsPure p A)
    (φ : G →+ H) (hφ : IsHeightPreserving p φ) :
    IsPure p (A.map φ) := by
  intro n x hx
  rcases x.property with ⟨a, haA, hax⟩
  have hx' : φ a ∈ pPow p n (G := H) := by
    simpa [hax] using hx
  rw [← ulmSubgroup_nat (p := p) n] at hx'
  have ha_pow : a ∈ pPow p n (G := G) := by
    rw [← ulmSubgroup_nat (p := p) n]
    exact (hφ a n).mpr hx'
  rcases hA n ⟨a, haA⟩ ha_pow with ⟨b, hb⟩
  refine ⟨⟨φ b, ⟨b, b.property, rfl⟩⟩, ?_⟩
  ext
  have hb' : p ^ n • (b : G) = a := congrArg (fun z : A ↦ (z : G)) hb
  simpa [map_nsmul] using (congrArg φ hb').trans hax

/-- A height-preserving map `φ : A → B` between subgroups carries a pure `A` to a pure
image `φ(A) ≤ H`. -/
lemma IsPure.range_of_heightPresOn [Fact p.Prime] {A : AddSubgroup G} {B : AddSubgroup H}
    (hA : IsPure p A) (φ : A →+ B) (hφ : IsHeightPresOn p φ) :
    IsPure p ((⊤ : AddSubgroup A).map (B.subtype.comp φ)) := by
  intro n x hx
  rcases x.property with ⟨a, _haA, hax⟩
  have hx' : ((B.subtype.comp φ) a : H) ∈ pPow p n (G := H) := by
    simpa [hax] using hx
  rw [← ulmSubgroup_nat (p := p) (G := H) n] at hx'
  have ha_pow : (a : G) ∈ pPow p n (G := G) := by
    rw [← ulmSubgroup_nat (p := p) (G := G) n]
    exact (hφ a n).mpr hx'
  rcases hA n a ha_pow with ⟨b, hb⟩
  refine ⟨⟨(B.subtype.comp φ) b, ⟨b, by simp, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  calc
    p ^ n • ((B.subtype.comp φ) b : H) = (B.subtype.comp φ) a := by
      simpa [AddMonoidHom.comp_apply, map_nsmul] using congrArg (B.subtype.comp φ) hb
    _ = (x : H) := by simpa using hax
