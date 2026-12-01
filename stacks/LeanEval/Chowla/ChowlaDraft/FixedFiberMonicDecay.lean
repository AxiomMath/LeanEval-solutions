import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiberSumBounds
import LeanEval.Chowla.ChowlaDraft.FixedFiberDecay

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Decay of monic degree sums from fixed-fiber bounds

Converts explicit good- and bad-fiber bounds with positive exponent gaps into an `o(q^d)` bound for weighted sums over monic polynomials of degree `d` (`isLittleO_monicDegree_of_fixed_fiber_bounds`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics
open scoped Polynomial

variable {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p]

local notation "q" => (Nat.card F : ℝ)

/-- The finite exceptional-fiber estimate simplifies using the exact total number
of derivative fibers, without estimating that number asymptotically. -/
theorem norm_monicDegree_le_fixed_fiber_envelope (d : ℕ) (a : F[X] → ℤ)
    (ha : ∀ f, ‖a f‖ ≤ 1) (Bad : monicDerivativeSet F d → Prop)
    {α β Cbad Cgood : ℝ} (hq : 1< q) (hCgood : 0≤ Cgood)
    (hbad : (Nat.card {v : monicDerivativeSet F d // Bad v} : ℝ) ≤
      Cbad*q^(α*(d : ℝ)))
    (hgood : ∀ v : monicDerivativeSet F d, ¬Bad v →
      ‖∑' s : Polynomial.degreeLT F ((d+p-1)/p),
        a ((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)‖ ≤
          Cgood*q^((1-β)*(((d+p-1)/p : ℕ) : ℝ))) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, a f.val‖ ≤
      Cbad*q^(α*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
        Cgood*q^((d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ)) := by
  have hq0 : 0< q := lt_trans zero_lt_one hq
  let t := (d+p-1)/p
  let L := (Nat.card (monicDerivativeSet F d) : ℝ)
  have hcard : L*q^(t : ℝ) = q^(d : ℝ) := by
    simpa only [L, t, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ℝ)) (card_monicDerivativeSet_mul_pow (F := F) (p := p) d)
  have hle : (Nat.card {v : monicDerivativeSet F d // ¬Bad v} : ℝ) ≤ L := by
    dsimp only [L]
    exact_mod_cast (Nat.card_le_card_of_injective
      (Subtype.val : {v : monicDerivativeSet F d // ¬Bad v} → monicDerivativeSet F d)
      Subtype.val_injective)
  have hb : Cbad*q^(α*(d : ℝ))*q^t = Cbad*q^(α*(d : ℝ)+(t : ℝ)) := by
    rw [← Real.rpow_natCast q t, mul_assoc, ← Real.rpow_add hq0]
  have hg : L*(Cgood*q^((1-β)*(t : ℝ))) = Cgood*q^((d : ℝ)-β*(t : ℝ)) := by
    rw [show (1-β)*(t : ℝ) = (t : ℝ)+(-β*(t : ℝ)) by ring, Real.rpow_add hq0]
    calc
      L*(Cgood*(q^(t : ℝ)*q^(-β*(t : ℝ)))) =
          Cgood*(L*q^(t : ℝ))*q^(-β*(t : ℝ)) := by ring
      _ = Cgood*q^((d : ℝ)-β*(t : ℝ)) := by
        rw [hcard, mul_assoc, ← Real.rpow_add hq0]
        congr 2
        ring
  calc
    _ ≤ (Nat.card {v : monicDerivativeSet F d // Bad v} : ℝ)*q^t +
        (Nat.card {v : monicDerivativeSet F d // ¬Bad v} : ℝ)*
          (Cgood*q^((1-β)*(t : ℝ))) :=
      norm_tsum_monicDegree_le_exceptional_fibers (p := p) d a ha Bad _ hgood
    _ ≤ (Cbad*q^(α*(d : ℝ)))*q^t + L*(Cgood*q^((1-β)*(t : ℝ))) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hbad (pow_nonneg hq0.le _)
      · exact mul_le_mul_of_nonneg_right hle
          (mul_nonneg hCgood (Real.rpow_nonneg hq0.le _))
    _ = _ := by rw [hb, hg]

/-- Explicit good- and bad-fiber bounds with positive exponent gaps imply decay of
the complete monic-degree sum. Both fiber estimates remain assumptions. -/
theorem isLittleO_monicDegree_of_fixed_fiber_bounds (a : F[X] → ℤ)
    (ha : ∀ f, ‖a f‖ ≤ 1) (Bad : ∀ d, monicDerivativeSet F d → Prop)
    {γ β Cbad Cgood : ℝ} (hq : 1< q)
    (hgap : (1/2+γ)+1/(p : ℝ)<1) (hβ : 0<β)
    (hCbad : 0≤ Cbad) (hCgood : 0≤ Cgood)
    (hbad : ∀ᶠ d : ℕ in atTop,
      (Nat.card {v : monicDerivativeSet F d // Bad d v} : ℝ) ≤
        Cbad*q^((1/2+γ)*(d : ℝ)))
    (hgood : ∀ᶠ d : ℕ in atTop, ∀ v : monicDerivativeSet F d, ¬Bad d v →
      ‖∑' s : Polynomial.degreeLT F ((d+p-1)/p),
        a ((monicDerivativeRepresentative d v : F[X])+(s : F[X])^p)‖ ≤
          Cgood*q^((1-β)*(((d+p-1)/p : ℕ) : ℝ))) :
    (fun d : ℕ => ∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, a f.val) =o[atTop]
      (fun d : ℕ => q^d) := by
  apply isLittleO_of_fixed_fiber_envelope _ hq (Fact.out : p.Prime).pos hgap hβ hCbad hCgood
  filter_upwards [hbad, hgood] with d hd hg
  exact norm_monicDegree_le_fixed_fiber_envelope d a ha (Bad d) hq hCgood hd hg

end ChowlaAndTwinPrimeOverFqT
