module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV: `H^i_c(X'_{k̄}, 𝓛) = 0` for `i ≠ 2` — linear-algebra skeleton (BLUEPRINT-CS-L1.md §5)

The vanishing field of `Assembly.FrobeniusData` is derived here from the *shape* of the cohomological
input, stripped of all sheaf theory.  Route (decision recorded in `BLUEPRINT-CS-L1.md`, section PV):
**full-`T'` Leray** for `π : X' → T' = 𝔸¹∖{0,1}` (not Artin vanishing + duality: the pin has Poincaré
duality only for curves).  With `F = R¹π_! 𝓛` (constructible on `T'`; `R⁰π_! = R²π_! = 0` at every geometric
point, leaf A3a at all `r ∈ T'`):

* `A i = H^i_c(X', 𝓛)`, `B i = H^i_c(T', F)`, `A i ≃ B (i-1)` (Leray, leaves C1–C3–);
* `B 0 = 0` (`F` has no punctual sections, so `H⁰_c` of the affine curve `T'` vanishes);
* `B i = 0` for `i < 0` and `i ≥ 3` (cohomological dimension of a curve);
* excision for the dense open `U_g ⊆ T'` with `Z = T' ∖ U_g` finite: `C i = H^i_c(U_g, G_κ) → B i → Z i`
  exact, `Z i = 0` for `i ≥ 1` (finite set of points);
* `C 2 = 0`: geometric coinvariants of `G_κ` vanish (V3: `G` irreducible of rank 2 ⇒ no rank-one quotient,
  from the exact second moment, `SecondMoment.lean`, `InvariantLine.lean`, `SingleConstituent.lean`).

Everything below is then pure linear algebra: `pv_vanishing`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum.PV

open Module

/-- The cohomological input of PV over a field `E` (`= ℚ_ℓ`): the groups `H^i_c(X')`, `H^i_c(T', F)`,
`H^i_c(U_g, G_κ)`, `H^i_c(Z, F|_Z)`, the Leray isomorphism and the excision maps. -/
structure PVInput (E : Type*) [Field E] where
  /-- `H^i_c(X'_{k̄}, 𝓛)` -/
  A : ℤ → Type*
  /-- `H^i_c(T'_{k̄}, R¹π_! 𝓛)` -/
  B : ℤ → Type*
  /-- `H^i_c(U_{g,k̄}, G_κ)` -/
  C : ℤ → Type*
  /-- `H^i_c(Z_{k̄}, R¹π_! 𝓛 |_Z)` -/
  Z : ℤ → Type*
  [addA : ∀ i, AddCommGroup (A i)]
  [addB : ∀ i, AddCommGroup (B i)]
  [addC : ∀ i, AddCommGroup (C i)]
  [addZ : ∀ i, AddCommGroup (Z i)]
  [modA : ∀ i, Module E (A i)]
  [modB : ∀ i, Module E (B i)]
  [modC : ∀ i, Module E (C i)]
  [modZ : ∀ i, Module E (Z i)]
  /-- Leray (leaves C1–C3): `H^i_c(X') ≃ H^{i-1}_c(T', R¹π_! 𝓛)` -/
  leray : ∀ i, A i ≃ₗ[E] B (i - 1)
  /-- excision `H^i_c(U_g, G_κ) → H^i_c(T', F)` -/
  ext : ∀ i, C i →ₗ[E] B i
  /-- restriction `H^i_c(T', F) → H^i_c(Z, F|_Z)` -/
  res : ∀ i, B i →ₗ[E] Z i
  /-- exactness of the excision sequence in the middle -/
  exact : ∀ i, Function.Exact (ext i) (res i)

attribute [instance] PVInput.addA PVInput.addB PVInput.addC PVInput.addZ
  PVInput.modA PVInput.modB PVInput.modC PVInput.modZ

variable {E : Type*} [Field E]

/-- The vanishing hypotheses on the pieces (each a separate leaf, see `BLUEPRINT-CS-L1.md`, section PV). -/
structure PVVanishing (P : PVInput E) : Prop where
  /-- negative degrees (`H^i_c = 0` for `i < 0`) -/
  B_neg : ∀ i, i < 0 → Subsingleton (P.B i)
  /-- `F` has no punctual sections: `H⁰_c(T', F) = 0` -/
  B_zero : Subsingleton (P.B 0)
  /-- cohomological dimension of a curve: `H^i_c(T', F) = 0` for `i ≥ 3` -/
  B_high : ∀ i, 3 ≤ i → Subsingleton (P.B i)
  /-- finite `Z`: `H^i_c(Z, F|_Z) = 0` for `i ≥ 1` -/
  Z_pos : ∀ i, 1 ≤ i → Subsingleton (P.Z i)
  /-- `H²_c(U_g, G_κ) = 0` (geometric coinvariants; V3) -/
  C_two : Subsingleton (P.C 2)

/-- Excision plus `H^i_c(Z) = 0` and `H^i_c(U_g) = 0` give `H^i_c(T', F) = 0`. -/
theorem subsingleton_B_of_C {P : PVInput E} (i : ℤ) (hZ : Subsingleton (P.Z i))
    (hC : Subsingleton (P.C i)) : Subsingleton (P.B i) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : P.B i, x = 0 from (h x).trans (h y).symm
  intro x
  obtain ⟨c, rfl⟩ := (P.exact i x).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim c 0, map_zero]

/-- **PV** (linear-algebra form): `H^i_c(X', 𝓛) = 0` for all `i ≠ 2`. -/
theorem pv_vanishing {P : PVInput E} (h : PVVanishing P) (i : ℤ) (hi : i ≠ 2) :
    Subsingleton (P.A i) := by
  have hB : Subsingleton (P.B (i - 1)) := by
    rcases lt_trichotomy i 2 with h2 | h2 | h2
    · rcases lt_or_ge (i - 1) 0 with h0 | h0
      · exact h.B_neg _ h0
      · have : i - 1 = 0 := by omega
        rw [this]; exact h.B_zero
    · exact absurd h2 hi
    · rcases eq_or_lt_of_le (show (2 : ℤ) ≤ i - 1 by omega) with h3 | h3
      · rw [← h3]
        exact subsingleton_B_of_C _ (h.Z_pos 2 (by norm_num)) h.C_two
      · exact h.B_high _ (by omega)
  exact (P.leray i).toEquiv.subsingleton

/-- Dimension form, as in `FrobeniusData.vanishing`. -/
theorem pv_finrank_eq_zero {P : PVInput E} (h : PVVanishing P) (i : ℤ) (hi : i ≠ 2) :
    finrank E (P.A i) = 0 :=
  haveI := pv_vanishing h i hi
  Module.finrank_zero_of_subsingleton

end DirichletWeylBound.CharSum.PV
