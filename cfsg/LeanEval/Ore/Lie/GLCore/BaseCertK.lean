module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.CanonForm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Certificates for the finite base cases of the glcore tower

* `cycFact_of_cert`: `A * C = B`, `φ(B) = 0 = φ(C)`, Krylov matrices of `B`, `C` invertible, `C` invertible
  ⇒ `CycFact φ A`.
* `Ent`, `tableOk`: class-representative tables over `ZMod p`, checked by `decide +kernel`.
* `gow_of_table`: from a verified table to a statement about every `A` over any field with `p` elements.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

/-! ### Cyclicity from a cyclic vector -/

/-- Krylov matrix: columns `v, B v, …, B^{e-1} v`. -/
@[expose] def kry {R : Type*} [CommRing R] {e : ℕ} (B : Matrix (Fin e) (Fin e) R) (v : Fin e → R) :
    Matrix (Fin e) (Fin e) R :=
  Matrix.of fun i j => (B ^ (j : ℕ) *ᵥ v) i

theorem isCyc_of_kry {K : Type*} [Field K] {e : ℕ} {φ : K[X]} (hm : φ.Monic)
    (hd : φ.natDegree = e) {B : Matrix (Fin e) (Fin e) K} (v : Fin e → K) (hB : aeval B φ = 0)
    (hK : IsUnit (kry B v).det) : IsCyc B φ := by
  have hdvd : minpoly K B ∣ φ := minpoly.dvd K B hB
  have hlow : e ≤ (minpoly K B).natDegree := by
    by_contra hlt
    push Not at hlt
    haveI : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
    have h0 : aeval B (minpoly K B) = 0 := minpoly.aeval K B
    have key : (aeval B (minpoly K B)) *ᵥ v
        = (kry B v) *ᵥ (fun k : Fin e => (minpoly K B).coeff k) := by
      rw [aeval_eq_sum_range' hlt, Matrix.sum_mulVec]
      ext i
      simp only [kry, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact (Fin.sum_univ_eq_sum_range (fun k => (minpoly K B).coeff k * ∑ x_1,
        (B ^ k : Matrix (Fin e) (Fin e) K) i x_1 * v x_1) e).symm.trans
        (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [h0, Matrix.zero_mulVec] at key
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hK.ne_zero key.symm
    apply minpoly.ne_zero_of_finite K B
    ext n
    by_cases hn : n < e
    · have := congrFun hz ⟨n, hn⟩
      simpa using this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hmin : minpoly K B = φ :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Matrix.isIntegral B)) hm hdvd (by omega)).symm
  refine ⟨?_, hmin⟩
  have hcd : (minpoly K B) ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have hnd : B.charpoly.natDegree = e := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← hmin]
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Matrix.isIntegral B))
    B.charpoly_monic hcd (by omega)).symm ▸ rfl

theorem cycFact_of_cert {K : Type*} [Field K] {e : ℕ} {φ : K[X]} (hm : φ.Monic)
    (hd : φ.natDegree = e) (A B C : Matrix (Fin e) (Fin e) K) (v w : Fin e → K)
    (hAC : A * C = B) (hB : aeval B φ = 0) (hC : aeval C φ = 0)
    (hKB : IsUnit (kry B v).det) (hKC : IsUnit (kry C w).det) (hCu : IsUnit C.det) :
    CycFact φ A := by
  refine ⟨B, C⁻¹, ?_, ?_, isCyc_of_kry hm hd v hB hKB, ?_⟩
  · rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit hCu.unit ▸ hCu.unit⁻¹.isUnit)
  · rw [← hAC, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCu, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_nonsing_inv C hCu]
    exact isCyc_of_kry hm hd w hC hKC

theorem cycFact_of_cert2 {K : Type*} [Field K] {e : ℕ} {φ : K[X]} (hm : φ.Monic)
    (hd : φ.natDegree = e) (A B C Cm KB KC : Matrix (Fin e) (Fin e) K) (v : Fin e → K)
    (hCm : aeval Cm φ = 0) (hKv : IsUnit (kry Cm v).det)
    (hAC : A * C = B) (hB : B * KB = KB * Cm) (hC : C * KC = KC * Cm)
    (hKB : IsUnit KB.det) (hKC : IsUnit KC.det) (hCu : IsUnit C.det) : CycFact φ A := by
  have hcm := isCyc_of_kry hm hd v hCm hKv
  have conj : ∀ (X Kx : Matrix (Fin e) (Fin e) K), IsUnit Kx.det → X * Kx = Kx * Cm → IsCyc X φ := by
    intro X Kx hu h
    have h1 : Kx * Kx⁻¹ = 1 := Matrix.mul_nonsing_inv Kx hu
    have h2 : Kx⁻¹ * Kx = 1 := Matrix.nonsing_inv_mul Kx hu
    have := isCyc_conjM Kx Kx⁻¹ h1 h2 hcm
    have e1 : X = Kx * Cm * Kx⁻¹ := by
      rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [e1]; exact this
  refine ⟨B, C⁻¹, ?_, ?_, conj B KB hKB hB, ?_⟩
  · rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit hCu.unit ▸ hCu.unit⁻¹.isUnit)
  · rw [← hAC, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCu, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_nonsing_inv C hCu]
    exact conj C KC hKC hC

/-! ### Polynomials as coefficient lists -/

@[expose] noncomputable def listPoly {R : Type*} [CommSemiring R] : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * listPoly cs

@[expose] def evalMat {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List R → Matrix ι ι R → Matrix ι ι R
  | [], _ => 0
  | c :: cs, M => c • (1 : Matrix ι ι R) + M * evalMat cs M

theorem aeval_listPoly {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cs : List R) (M : Matrix ι ι R) : aeval M (listPoly cs) = evalMat cs M := by
  induction cs with
  | nil => simp [listPoly, evalMat]
  | cons c cs ih =>
    simp [listPoly, evalMat, ih, Algebra.algebraMap_eq_smul_one]

theorem evalMat_map {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : R →+* S) (cs : List R) (M : Matrix ι ι R) :
    evalMat (cs.map F) (M.map F) = (evalMat cs M).map F := by
  induction cs with
  | nil => simp [evalMat]
  | cons c cs ih =>
    simp only [evalMat, List.map_cons, ih]
    have h := map_mul F.mapMatrix M (evalMat cs M)
    simp only [RingHom.mapMatrix_apply] at h
    have h1 : (c • (1 : Matrix ι ι R)).map F = F c • (1 : Matrix ι ι S) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [Matrix.map_add, h, h1]
    exact fun a b => map_add F a b

end CFSG.LeanEval.Ore.GLCore
