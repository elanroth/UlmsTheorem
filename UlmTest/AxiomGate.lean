/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import Ulm.Theorem

/-!
# Axiom check for Ulm's theorem

This file guards against an unfinished proof. It pins the axioms used by `ulm_theorem`,
`ulm_invariants_of_iso` and `iso_of_ulm_invariants` to Lean's three standard axioms
`propext`, `Classical.choice` and `Quot.sound`, with `#guard_msgs` on `#print axioms`. A
`sorry` anywhere in the transitive proof appears in this list as `sorryAx`, and so does any
new axiom, so either one makes this file fail to compile. This catches what a text search
for `sorry` cannot: a hole in a dependency, which the editor does not flag in the file that
uses it.
-/

/-- info: 'ulm_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ulm_theorem

/-- info: 'ulm_invariants_of_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ulm_invariants_of_iso

/-- info: 'iso_of_ulm_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iso_of_ulm_invariants
