/- Vendored from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit f0db0fdb27211d37c49fc67c79c7c23115698d2f, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 16edf57de79 / Lean v4.34.0-rc2. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

/-! Compat lemmas (group d): present in newer Mathlib's `EllipticCurve/Reduction.lean`, missing at
our pin. -/

@[expose] public section

-- These lemmas are now in Mathlib (`Mathlib.AlgebraicGeometry.EllipticCurve.Reduction`).
