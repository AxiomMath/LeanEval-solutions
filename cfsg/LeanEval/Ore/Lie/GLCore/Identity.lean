module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.GLCore.PhiOne
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# The identity has every φ-factorisation: `1 = B * B⁻¹`

Take `B` conjugate to the companion matrix of `f`; `range φ(B)` is a proper subspace and
`ker φ(B) ≠ 0` (`φ ∣ f`), and `GL` acts transitively enough on pairs `(c0, r0)` (with prescribed
`r0 ⬝ᵥ c0`) to move `c0` off `range φ(B)` and make `r0` nonzero on `ker φ(B)`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_isCyc {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = Fintype.card ι) :
    ∃ B : Matrix ι ι K, IsCyc B f := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hf0
  let e : ι ≃ Fin pb.dim := Fintype.equivFinOfCardEq (by simp [hdim, hdeg])
  let b : Module.Basis ι K (AdjoinRoot f) := pb.basis.reindex e.symm
  let B := Algebra.leftMulMatrix b (AdjoinRoot.root f)
  have hmin : minpoly K B = f := by
    rw [minpoly.algHom_eq (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b),
      AdjoinRoot.minpoly_root hf0, hf.leadingCoeff]
    simp
  refine ⟨B, ?_, hmin⟩
  have hd := Matrix.minpoly_dvd_charpoly B
  rw [hmin] at hd
  exact eq_of_monic_of_dvd_of_natDegree_le hf B.charpoly_monic hd
    (by rw [Matrix.charpoly_natDegree_eq_dim, hdeg])

theorem phiFact_one {φ f : K[X]} (hφ : Irreducible φ) (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card ι) (h0 : f.coeff 0 ≠ 0) (hdvd : φ ∣ f)
    (c0 r0 : ι → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) : PhiFact φ f 1 c0 r0 := by
  classical
  obtain ⟨B0, hB0⟩ := exists_isCyc hf hdeg
  have hdet0 : IsUnit B0.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hB0.1]
    exact (isUnit_one.neg.pow _).mul (isUnit_iff_ne_zero.2 h0)
  have hMsing : ¬ IsUnit (aeval B0 φ) := by
    intro hu
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hf.ne_zero (by simpa using hg)
    have h1 : aeval B0 φ * aeval B0 g = 0 := by
      rw [← map_mul, ← hg]; exact hB0.aeval_eq_zero
    have h2 : aeval B0 g = 0 := (hu.mul_right_eq_zero).1 h1
    have h3 : f ∣ g := hB0.dvd h2
    rw [hg] at h3
    have h4 : φ * g ∣ 1 * g := by simpa using h3
    exact hφ.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg0).1 h4))
  have hdetM : (aeval B0 φ).det = 0 := by
    by_contra h
    exact hMsing ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetM
  obtain ⟨w, hw, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetM
  have hι : 1 ≤ Fintype.card ι := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    exact hc (Subsingleton.elim _ _)
  obtain ⟨P, Pi, h1, h2, hP1, hP2⟩ := exists_P hι w r0 c0 z hw hr hc hz
  have hPu : IsUnit P := ⟨⟨P, Pi, h1, h2⟩, rfl⟩
  have hPiu : IsUnit Pi := ⟨⟨Pi, P, h2, h1⟩, rfl⟩
  have hdetB : IsUnit (P * B0 * Pi).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (((Matrix.isUnit_iff_isUnit_det _).1 hPu).mul hdet0).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 hPiu)
  have hBc : IsCyc (P * B0 * Pi) f := hB0.conj P Pi h1 h2
  refine ⟨P * B0 * Pi, (P * B0 * Pi)⁻¹, Matrix.isUnit_nonsing_inv_det _ hdetB,
    (Matrix.mul_nonsing_inv _ hdetB).symm, hBc, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv _ hdetB]; exact hBc
  · intro v hv
    rw [aeval_conj P Pi B0 h1 h2] at hv
    have e : Pi * (P * aeval B0 φ * Pi) = aeval B0 φ * Pi := by
      calc Pi * (P * aeval B0 φ * Pi) = (Pi * P) * aeval B0 φ * Pi := by simp only [mul_assoc]
        _ = _ := by rw [h2, one_mul]
    have h4 : aeval B0 φ *ᵥ (Pi *ᵥ v) = Pi *ᵥ c0 := by
      rw [← hv]
      simp only [Matrix.mulVec_mulVec, e]
    apply hP1
    rw [← h4, Matrix.dotProduct_mulVec, hwM, zero_dotProduct]
  · refine ⟨P *ᵥ z, ?_, hP2⟩
    have e2 : P * aeval B0 φ * Pi * P = P * aeval B0 φ := by
      simp only [mul_assoc, h2, mul_one]
    rw [Matrix.nonsing_inv_nonsing_inv _ hdetB, aeval_conj P Pi B0 h1 h2, Matrix.mulVec_mulVec, e2,
      ← Matrix.mulVec_mulVec, hMz, Matrix.mulVec_zero]

end CFSG.LeanEval.Ore.GLCore
