module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteBoundaryDiagonal
public import Mathlib.Algebra.Field.ZMod

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimeBoundaryClassification

open Complex

variable {p : ℕ} [Fact p.Prime]

/-- The two Bruhat strata exhaust a finite prime-level boundary kernel.
The value at the zero vector is kept as an explicit, discharged support premise. -/
theorem value (K : ZMod p → ZMod p → ℂ) (κ : DirichletCharacter ℂ p)
    (hU : ∀ (c d b : ZMod p), K c (c * b + d) = K c d)
    (hD : ∀ (u : (ZMod p)ˣ) (c d : ZMod p),
      K ((u⁻¹ : (ZMod p)ˣ) * c) ((u : ZMod p) * d) = K c d * κ (u : ZMod p))
    (h0 : K 0 0 = 0) (c d : ZMod p) :
    K c d = if c = 0 then κ d * K 0 1 else κ⁻¹ c * K 1 0 := by
  classical
  by_cases hc : c = 0
  · rw [ite_eq_left hc, hc]
    by_cases hd : d = 0
    · have hk0 : κ (0 : ZMod p) = 0 := κ.map_nonunit not_isUnit_zero
      rw [hd, h0, hk0, zero_mul]
    · have h := hD (Units.mk0 d hd) 0 1
      simpa [mul_comm] using h
  · rw [ite_eq_right hc]
    have h := hD (Units.mk0 c hc) c d
    have hu : K 1 (c*d) = K 1 0 := by simpa using hU 1 0 (c*d)
    have he : K 1 0 = K c d * κ c := by
      have hh : K 1 (c*d) = K c d * κ c := by simpa [hc] using h
      exact hu.symm.trans hh
    rw [MulChar.inv_apply_eq_inv']
    calc
      K c d = (κ c)⁻¹ * (K c d * κ c) := by
        have hn : κ c ≠ 0 := by
          intro hz
          exact (MulChar.apply_eq_zero_iff.mp hz) (isUnit_iff_ne_zero.mpr hc)
        field_simp
      _ = (κ c)⁻¹ * K 1 0 := by rw [← he]

end DirichletWeylBound.PrimeBoundaryClassification
