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
public import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

/-! Compat lemmas (group d): present in newer Mathlib, missing at our pin. -/

@[expose] public section

namespace TauCeti.CompatD

theorem span_singleton_dvd_span_singleton_iff_dvd {R : Type*} [CommRing R] {a b : R} :
    Ideal.span {a} ∣ Ideal.span ({b} : Set R) ↔ a ∣ b :=
  ⟨fun h => Ideal.span_singleton_le_span_singleton.mp (Ideal.le_of_dvd h),
   fun ⟨c, hc⟩ => ⟨Ideal.span {c}, by rw [hc, Ideal.span_singleton_mul_span_singleton]⟩⟩

end TauCeti.CompatD
