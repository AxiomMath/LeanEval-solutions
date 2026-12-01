module

public import LeanEval.Ore.Lie.GLCore.ExcGlue
public import LeanEval.Ore.Lie.GLCore.Identity

/-!
# Determinant fix: the centraliser of a cyclic matrix with a coprime splitting `p * r`
contains matrices of determinant `c ^ deg p` for every `c` (P2 helper).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isCyc_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Matrix κ κ K} {f : K[X]}
    (hB : IsCyc B f) (e : κ ≃ ι) : IsCyc (Matrix.reindex e e B) f := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_reindex]; exact hB.1
  · have := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K e) B
    rw [show (Matrix.reindexAlgEquiv K K e) B = Matrix.reindex e e B from rfl] at this
    rw [this]; exact hB.2

theorem exists_comm_det_pow {B : Matrix ι ι K} {p r : K[X]} (hB : IsCyc B (p * r))
    (hcop : IsCoprime p r) (c : K) :
    ∃ u : Matrix ι ι K, u * B = B * u ∧ u.det = c ^ p.natDegree := by
  have hmon := hB.monic
  have hpr0 : p * r ≠ 0 := hmon.ne_zero
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpr0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hpr0
  have hcard : Fintype.card ι = p.natDegree + r.natDegree := by
    rw [← hB.natDegree_eq, Polynomial.natDegree_mul hp0 hr0]
  have hlc : p.leadingCoeff * r.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul]; exact hmon
  have hlp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  have hlr : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hr0
  set p0 : K[X] := C p.leadingCoeff⁻¹ * p with hp0d
  set r0 : K[X] := C r.leadingCoeff⁻¹ * r with hr0d
  have hp0m : p0.Monic := by
    rw [Polynomial.Monic, hp0d, Polynomial.leadingCoeff_mul, leadingCoeff_C]; field_simp
  have hr0m : r0.Monic := by
    rw [Polynomial.Monic, hr0d, Polynomial.leadingCoeff_mul, leadingCoeff_C]; field_simp
  have hdp : p0.natDegree = p.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlp)
  have hdr : r0.natDegree = r.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlr)
  have hprod : p0 * r0 = p * r := by
    have : C p.leadingCoeff⁻¹ * C r.leadingCoeff⁻¹ = (1 : K[X]) := by
      rw [← C_mul, ← mul_inv, hlc, inv_one, C_1]
    calc p0 * r0 = (C p.leadingCoeff⁻¹ * C r.leadingCoeff⁻¹) * (p * r) := by
          rw [hp0d, hr0d]; ring
      _ = p * r := by rw [this, one_mul]
  have hcop0 : IsCoprime p0 r0 := by
    rw [hp0d, hr0d]
    exact (isCoprime_mul_unit_left_left (isUnit_C.2 (inv_ne_zero hlp).isUnit) _ _).2
      ((isCoprime_mul_unit_left_right (isUnit_C.2 (inv_ne_zero hlr).isUnit) _ _).2 hcop)
  obtain ⟨P, hP⟩ := exists_isCyc (ι := Fin p.natDegree) hp0m (by simp [hdp])
  obtain ⟨R, hR⟩ := exists_isCyc (ι := Fin r.natDegree) hr0m (by simp [hdr])
  have hB0 : IsCyc (fromBlocks P 0 0 R) (p * r) := by
    rw [← hprod]; exact isCyc_upper_coprime hcop0 P hP R hR 0
  let e : ι ≃ Fin p.natDegree ⊕ Fin r.natDegree := Fintype.equivOfCardEq (by simp [hcard])
  have hB1 := isCyc_reindex hB0 e.symm
  obtain ⟨g, hg⟩ := isCyc_conj hB hB1
  set U0 : Matrix (Fin p.natDegree ⊕ Fin r.natDegree) (Fin p.natDegree ⊕ Fin r.natDegree) K :=
    fromBlocks (c • 1) 0 0 1 with hU0
  set u1 : Matrix ι ι K := Matrix.reindexAlgEquiv K K e.symm U0 with hu1
  set B1 : Matrix ι ι K := Matrix.reindexAlgEquiv K K e.symm (fromBlocks P 0 0 R) with hB1d
  have hcomm : U0 * fromBlocks P 0 0 R = fromBlocks P 0 0 R * U0 := by
    simp [hU0, fromBlocks_multiply]
  have hcomm1 : u1 * B1 = B1 * u1 := by
    have h := congrArg (Matrix.reindexAlgEquiv K K e.symm) hcomm
    rwa [map_mul, map_mul] at h
  have h1 : (g : Matrix ι ι K) * (g⁻¹ : GL ι K) = 1 := by simp
  have h2 : (g⁻¹ : GL ι K) * (g : Matrix ι ι K) = 1 := by simp
  have key1 : ∀ X : Matrix ι ι K, (g : Matrix ι ι K) * ((g⁻¹ : GL ι K) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have key2 : ∀ X : Matrix ι ι K, ((g⁻¹ : GL ι K) : Matrix ι ι K) * ((g : Matrix ι ι K) * X) = X :=
    fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hBe : B = ((g⁻¹ : GL ι K) : Matrix ι ι K) * B1 * g := by
    have hg' : B1 = g * B * (g⁻¹ : GL ι K) := hg
    rw [hg']; simp only [Matrix.mul_assoc, key1, key2]
    rw [h2, Matrix.mul_one]
  refine ⟨((g⁻¹ : GL ι K) : Matrix ι ι K) * u1 * g, ?_, ?_⟩
  · rw [hBe]
    have : ((g⁻¹ : GL ι K) : Matrix ι ι K) * u1 * g * (((g⁻¹ : GL ι K) : Matrix ι ι K) * B1 * g)
        = ((g⁻¹ : GL ι K) : Matrix ι ι K) * (u1 * B1) * g := by
      simp only [Matrix.mul_assoc, key1]
    rw [this, hcomm1]
    simp only [Matrix.mul_assoc, key1]
  · have hdu : (((g⁻¹ : GL ι K) : Matrix ι ι K) * u1 * g).det = u1.det := by
      have := Matrix.det_units_conj (g⁻¹) u1
      simpa using this
    rw [hdu, hu1]
    simp [hU0, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- matrix-level determinant fix from a coprime splitting of the characteristic polynomial -/
theorem detFix_of_split {σ : K →+* K} {a : Matrix ι ι K} {f p r : K[X]} (ha : IsCyc a f)
    (hf : f = p * r) (hcop : IsCoprime p r)
    (hdet : ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ p.natDegree) = t * c ^ p.natDegree) :
    ∀ t : Kˣ, ∃ Z : Matrix ι ι K, Commute Z a ∧ IsUnit Z.det ∧ σ (t * Z.det) = t * Z.det := by
  intro t
  obtain ⟨c, hc⟩ := hdet t
  subst hf
  obtain ⟨Z, hZ, hZd⟩ := exists_comm_det_pow ha hcop (c : K)
  refine ⟨Z, hZ, ?_, ?_⟩
  · rw [hZd]; exact (c.isUnit.pow _)
  · rw [hZd]; exact hc

end CFSG.LeanEval.Ore.GLNielsen
