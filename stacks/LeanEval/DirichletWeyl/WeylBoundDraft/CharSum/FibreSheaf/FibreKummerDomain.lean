module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CurveUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Eisenstein

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The Kummer algebra `z^n = w / ((w-1)(bw-1))` over the fibre is a domain

For a field `L`, `b ∈ L` and `n > 0`, `famRing b [z] / (z^n - F)`, `F = w (w-1)⁻¹ (bw-1)⁻¹`, is a
domain (Eisenstein at `w = 0`, the valuation of `F` at `w = 0` being `1`).
-/

@[expose] public section

open Polynomial

namespace DirichletWeylBound.CharSum

theorem isDomain_adjoinRoot_fibre {L : Type} [Field L] (b : L) {n : ℕ} (hn : 0 < n)
    (F : famRing b)
    (hF : F * algebraMap L[X] (famRing b) ((Polynomial.X - 1) * (C b * Polynomial.X - 1)) =
      algebraMap L[X] (famRing b) Polynomial.X) :
    IsDomain (AdjoinRoot ((Polynomial.X : (famRing b)[X]) ^ n - C F)) := by
  set D : L[X] := (Polynomial.X - 1) * (C b * Polynomial.X - 1) with hDdef
  have hD0 : D.coeff 0 = 1 := by simp [hDdef, mul_coeff_zero]
  have hXD : ¬ (Polynomial.X : L[X]) ∣ D := by
    rw [X_dvd_iff, hD0]; exact one_ne_zero
  have hunit : ∀ y : Submonoid.powers (fibrePoly b),
      IsUnit (algebraMap L[X] (FractionRing L[X]) y) := by
    rintro ⟨_, m, rfl⟩
    have h0 : algebraMap L[X] (FractionRing L[X]) (fibrePoly b) ≠ 0 := by
      simpa using fibrePoly_ne_zero b
    simpa [map_pow] using (isUnit_iff_ne_zero.2 h0).pow m
  let φ : famRing b →+* FractionRing L[X] :=
    IsLocalization.lift (M := Submonoid.powers (fibrePoly b)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (fibrePoly b))
      (S := famRing b) (g := algebraMap L[X] (FractionRing L[X])) hunit).2 fun x y => ?_
    rw [(IsFractionRing.injective L[X] (FractionRing L[X])).eq_iff,
      (IsLocalization.injective (famRing b) (M := Submonoid.powers (fibrePoly b))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (fibrePoly_ne_zero b))).eq_iff]
  have hφalg : ∀ y, φ (algebraMap L[X] (famRing b) y) = algebraMap L[X] (FractionRing L[X]) y :=
    fun y => IsLocalization.lift_eq _ _
  have hDne : algebraMap L[X] (FractionRing L[X]) D ≠ 0 := by
    intro h
    have := (IsFractionRing.injective L[X] (FractionRing L[X])) (h.trans (map_zero _).symm)
    rw [this] at hD0; simp at hD0
  have hFφ : algebraMap L[X] (FractionRing L[X]) D * φ F =
      algebraMap L[X] (FractionRing L[X]) Polynomial.X := by
    rw [← hφalg, ← hφalg, ← map_mul, mul_comm, hF]
  have hG := Kummer.irreducible_C_mul_X_pow_sub_C_of_prime (prime_X (R := L)) hXD hn
  have hGp := Kummer.isPrimitive_C_mul_X_pow_sub_C_of_prime (prime_X (R := L)) hXD hn
  have hGm := (hGp.irreducible_iff_irreducible_map_fraction_map (K := FractionRing L[X])).1 hG
  have hmap : ((Polynomial.X : (famRing b)[X]) ^ n - C F).map φ =
      (Polynomial.X : (FractionRing L[X])[X]) ^ n - C (φ F) := by simp
  have hcalc : (C D * (Polynomial.X : L[X][X]) ^ n - C Polynomial.X).map
      (algebraMap L[X] (FractionRing L[X])) =
      C (algebraMap L[X] (FractionRing L[X]) D) *
        ((Polynomial.X : (FractionRing L[X])[X]) ^ n - C (φ F)) := by
    rw [mul_sub, ← C_mul, hFφ]
    simp
  have hirr : Irreducible ((Polynomial.X : (famRing b)[X]) ^ n - C F |>.map φ) := by
    rw [hmap]
    rw [hcalc] at hGm
    exact (irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2 hDne))).1 hGm
  exact Kummer.isDomain_adjoinRoot_of_irreducible_map φ hφ (monic_X_pow_sub_C _ hn.ne') hirr

end DirichletWeylBound.CharSum
