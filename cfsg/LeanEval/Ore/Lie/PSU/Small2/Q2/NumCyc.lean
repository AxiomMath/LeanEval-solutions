module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.Tab
public import LeanEval.Ore.Lie.GLCore.Bridge
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZStepAux

/-!
Numerical certificates for cyclicity of `3 × 3` matrices over a field, and transport along a
ring homomorphism from `F4`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Matrix Polynomial CFSG.LeanEval.Ore CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

theorem charpoly_three (M : Matrix (Fin 3) (Fin 3) K) :
    M.charpoly = X ^ 3 - C (tr3 M) * X ^ 2 + C (c2m3 M) * X - C (det3 M) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [tr3, c2m3, det3, Matrix.charmatrix_apply, Matrix.one_apply]
  ring

theorem krylovMat_eq_kry3 (A : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    krylovMat A v = kry3 A v := by
  ext i j
  fin_cases j <;> simp [krylovMat, kry3, pow_two, Matrix.mulVec_mulVec]

theorem isCyclicVec_of_unit_krylov' {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K)
    (h : IsUnit (krylovMat M v)) : IsCyclicVec M v := by
  intro x
  obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 h) x
  refine ⟨∑ j : Fin m, C (y j) * X ^ (j : ℕ), ?_⟩
  have hP : aeval M (∑ j : Fin m, C (y j) * X ^ (j : ℕ)) = ∑ j : Fin m, y j • M ^ (j : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [← hy, hP, Matrix.sum_mulVec]
  ext i
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [krylovMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- a vector with nonsingular Krylov matrix makes the matrix cyclic -/
theorem isCyc_of_kry3 (B : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (h : det3 (kry3 B v) ≠ 0) :
    IsCyc B B.charpoly := by
  have hu : IsUnit (krylovMat B v) := by
    rw [krylovMat_eq_kry3, Matrix.isUnit_iff_isUnit_det]
    have : (kry3 B v).det = det3 (kry3 B v) := by rw [Matrix.det_fin_three, det3]; ring
    rw [this]; exact isUnit_iff_ne_zero.2 h
  have hv := isCyclicVec_of_unit_krylov' B v hu
  refine ⟨rfl, ?_⟩
  have hint : IsIntegral K B := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K B ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have d2 : B.charpoly ∣ minpoly K B :=
    CFSG.LeanEval.Ore.F3.ann_of_cyclicVec hv _ (by rw [minpoly.aeval K B, Matrix.zero_mulVec])
  exact eq_of_monic_of_associated (minpoly.monic hint) B.charpoly_monic (associated_of_dvd_dvd d1 d2)


/-- `f = X³ + X² + 1` -/
@[expose] noncomputable def fPoly (K : Type*) [Field K] : K[X] := X ^ 3 + X ^ 2 + 1

/-- `g = X³ + X + 1` -/
@[expose] noncomputable def gPoly (K : Type*) [Field K] : K[X] := X ^ 3 + X + 1

section map

variable {L : Type*} [Field L] (φ : F4 →+* L)

theorem two_eq_zero_of_hom (φ : F4 →+* L) : (2 : L) = 0 := by
  have h : (2 : F4) = 0 := by decide
  have := congrArg φ h
  rw [map_ofNat, map_zero] at this
  exact this

theorem tr3_map (A : Matrix (Fin 3) (Fin 3) F4) : tr3 (A.map φ) = φ (tr3 A) := by
  simp [tr3, map_add]

theorem c2m3_map (A : Matrix (Fin 3) (Fin 3) F4) : c2m3 (A.map φ) = φ (c2m3 A) := by
  simp [c2m3, map_add, map_mul, map_sub]

theorem det3_map {R : Type*} [CommRing R] (ψ : R →+* L) (A : Matrix (Fin 3) (Fin 3) R) :
    det3 (A.map ψ) = ψ (det3 A) := by
  simp [det3, map_add, map_mul, map_sub]

theorem kry3_c0 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) (i : Fin 3) :
    kry3 A v i 0 = v i := by simp [kry3]

theorem kry3_c1 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) (i : Fin 3) :
    kry3 A v i 1 = (A *ᵥ v) i := by simp [kry3]

theorem kry3_c2 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) (i : Fin 3) :
    kry3 A v i 2 = (A *ᵥ (A *ᵥ v)) i := by simp [kry3]

theorem kry3_map (A : Matrix (Fin 3) (Fin 3) F4) (v : Fin 3 → F4) :
    kry3 (A.map φ) (φ ∘ v) = (kry3 A v).map φ := by
  have hw : φ ∘ (A *ᵥ v) = A.map φ *ᵥ (φ ∘ v) := funext fun k => RingHom.map_mulVec φ A v k
  ext i j
  fin_cases j
  · simp only [Fin.zero_eta, kry3_c0, Matrix.map_apply, Function.comp_apply]
  · simp only [Fin.mk_one, kry3_c1, Matrix.map_apply]
    exact (RingHom.map_mulVec φ A v i).symm
  · show kry3 (A.map φ) (φ ∘ v) i 2 = φ (kry3 A v i 2)
    rw [kry3_c2, kry3_c2, ← hw]
    exact (RingHom.map_mulVec φ A (A *ᵥ v) i).symm

theorem isCyc_f_of_cert (B : Matrix (Fin 3) (Fin 3) F4) (v : Fin 3 → F4)
    (h : NumCert 1 0 1 B v) : IsCyc (B.map φ) (fPoly L) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := isCyc_of_kry3 (B.map φ) (φ ∘ v) (by
    rw [kry3_map, det3_map]; exact (map_ne_zero φ).2 h4)
  have h2L := two_eq_zero_of_hom φ
  have : (B.map φ).charpoly = fPoly L := by
    rw [charpoly_three, tr3_map, c2m3_map, det3_map, h1, h2, h3, fPoly]
    simp only [map_one, map_zero]
    have h2' : (2 : L[X]) = 0 := by
      rw [show (2 : L[X]) = C 2 from (map_ofNat C 2).symm, h2L, map_zero]
    linear_combination (-(X ^ 2) - 1) * h2'
  rw [this] at hc
  exact hc

theorem isCyc_g_of_cert (B : Matrix (Fin 3) (Fin 3) F4) (v : Fin 3 → F4)
    (h : NumCert 0 1 1 B v) : IsCyc (B.map φ) (gPoly L) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := isCyc_of_kry3 (B.map φ) (φ ∘ v) (by
    rw [kry3_map, det3_map]; exact (map_ne_zero φ).2 h4)
  have h2L := two_eq_zero_of_hom φ
  have : (B.map φ).charpoly = gPoly L := by
    rw [charpoly_three, tr3_map, c2m3_map, det3_map, h1, h2, h3, gPoly]
    simp only [map_one, map_zero]
    have h2' : (2 : L[X]) = 0 := by
      rw [show (2 : L[X]) = C 2 from (map_ofNat C 2).symm, h2L, map_zero]
    linear_combination (-1) * h2'
  rw [this] at hc
  exact hc

end map

end CFSG.LeanEval.Ore.SUn.Small2.Q2
