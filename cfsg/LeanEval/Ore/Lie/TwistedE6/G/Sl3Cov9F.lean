module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9Main
public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Shape2

/-!
# `SL₃(F)`, `|F| = 9`: every `A ≠ 1` is `P c P⁻¹ · Q e Q⁻¹` once all shapes are covered
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3 Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

theorem GF9.cube_eq_one : ∀ b : GF9, b * b * b = 1 → b = 1 := by decide +kernel

theorem det3_shape3 (z s t : GF9) (hz : z ≠ 0) : det3 (shape3 z s t) = 1 := by
  simp only [det3, shape3]; field_simp; ring

theorem det3_shape2 (x y u s t : GF9) (hx : x * t = -1) : det3 (shape2 x y u s t) = 1 := by
  simp only [det3, shape2]; linear_combination (-1 : GF9) * hx

theorem sl3_cover_of_covAt (f : GF9 ≃+* F) {c e : M3 GF9} (hc : det3 c = 1) (he : det3 e = 1)
    (h3 : ∀ z s t, z ≠ 0 → CovAt c e (shape3 z s t))
    (h2 : ∀ x y u s t, x * t = -1 → CovAt c e (shape2 x y u s t))
    (A : SL(3, F)) (hA : A ≠ 1) :
    ∃ P Q : SL(3, F), A = P * slF f.toRingHom c hc * P⁻¹ * (Q * slF f.toRingHom e he * Q⁻¹) := by
  have hns : ∀ a : F, (A : Matrix (Fin 3) (Fin 3) F) ≠ a • 1 := by
    intro a ha
    apply hA
    have hd : a ^ 3 = 1 := by
      have := A.2
      rw [ha, Matrix.det_smul, Matrix.det_one] at this
      simpa using this
    have hb : f.symm a * f.symm a * f.symm a = 1 := by
      have := congrArg f.symm hd
      simpa [pow_succ, mul_assoc] using this
    have ha1 : a = 1 := by
      have := GF9.cube_eq_one _ hb
      simpa using congrArg f this
    apply Subtype.ext
    rw [ha, ha1]; simp
  obtain ⟨P0, hP0⟩ := sl3_shape A hns
  have hconj : ∀ T : SL(3, F), (A : Matrix (Fin 3) (Fin 3) F) * P0 = P0 * T →
      A = P0 * T * P0⁻¹ := by
    intro T h
    have hh : A * P0 = P0 * T := Subtype.ext (by simpa using h)
    exact eq_mul_inv_iff_mul_eq.2 hh
  rcases hP0 with ⟨z, s, t, hz, h⟩ | ⟨x, y, u, s, t, hxt, h⟩
  · have hz' : f.symm z ≠ 0 := by simpa using hz
    have hT := det3_shape3 (f.symm z) (f.symm s) (f.symm t) hz'
    obtain ⟨P, Q, hPQ⟩ := covAt_slF f.toRingHom hc he hT (h3 _ _ _ hz')
    have hmat : (slF f.toRingHom (shape3 (f.symm z) (f.symm s) (f.symm t)) hT :
        Matrix (Fin 3) (Fin 3) F) = !![0, 0, z⁻¹; 1, 0, s; 0, z, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slF_val, toMat, M3.map, shape3]
    refine ⟨P0 * P, P0 * Q, ?_⟩
    rw [hconj _ (by rw [hmat]; exact h), hPQ]; group
  · have hx' : f.symm x * f.symm t = -1 := by
      have := congrArg f.symm hxt
      simpa using this
    have hT := det3_shape2 (f.symm x) (f.symm y) (f.symm u) (f.symm s) (f.symm t) hx'
    obtain ⟨P, Q, hPQ⟩ := covAt_slF f.toRingHom hc he hT (h2 _ _ _ _ _ hx')
    have hmat : (slF f.toRingHom (shape2 (f.symm x) (f.symm y) (f.symm u) (f.symm s) (f.symm t)) hT :
        Matrix (Fin 3) (Fin 3) F) = !![0, x, u; 1, y, s; 0, 0, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slF_val, toMat, M3.map, shape2]
    refine ⟨P0 * P, P0 * Q, ?_⟩
    rw [hconj _ (by rw [hmat]; exact h), hPQ]; group

end CFSG.LeanEval.Ore.TwistedE6Core
