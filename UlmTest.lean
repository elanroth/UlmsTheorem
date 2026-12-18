/-
Copyright (c) 2026 Elan Roth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elan Roth
-/
import UlmTest.AxiomGate
import UlmTest.UlmDifferentialRegression

/-!
# Tests for the Ulm library

The `UlmTest` library is rooted at this file, so `lake build` compiles exactly the test
modules imported here; a test module that is not imported here is never compiled and so
can never fail.

* `UlmTest.AxiomGate`: `ulm_theorem` and its two directions use only Lean's three standard
  axioms.
* `UlmTest.UlmDifferentialRegression`: `ulm_theorem` correctly tells apart two finite
  groups that agree on order, number of cyclic summands and socle dimension.
-/
