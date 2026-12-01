module

public import LeanEval.Ore.Lie.GLFactor.SiegelTri
public import LeanEval.Ore.Lie.GLFactor.Repeated

/-!
# `glf_siegel_nt` for `|K| ≥ 4`: triangular Siegel-regular glue and the conjugation step
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {k : ℕ} {K : Type} [Field K]

theorem glue_siegel {w : K} (hw : w ≠ 0) (hww : w * w ≠ 1)
    (L U : Matrix (Fin (k+2)) (Fin (k+2)) K) (hL : RegUnitLower L) (hU : RegUnitUpper U) :
    ∃ s g : GL (Fin (k+2)) K, GLF.SiegelRegular (s : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      GLF.SiegelRegular (s : Matrix (Fin (k+2)) (Fin (k+2)) K)ᵀ ∧
      GLF.SiegelRegular ((g * s * g⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) ∧
      GLF.SiegelRegular ((g * s * g⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K)ᵀ ∧
      ((s * (g * s * g⁻¹)⁻¹ : GL (Fin (k+2)) K) : Matrix (Fin (k+2)) (Fin (k+2)) K) = L * U := by
  obtain ⟨hL0, hL1, hL2⟩ := hL
  obtain ⟨hU0, hU1, hU2⟩ := hU
  set β : Fin (k+2) → K := fun _ => w with hβdef
  have hβ : ∀ i, β i ≠ 0 := fun _ => hw
  have hpeel : PeelOK β := fun i => Or.inr (fun j _ => rfl)
  have hpeel' : PeelOK (fun i => (β i)⁻¹) := by
    intro i
    rcases hpeel i with h | h
    · left; intro j hj heq; exact h j hj (inv_injective heq)
    · right; intro j hj; show (β j)⁻¹ = (β i)⁻¹; rw [h j hj]
  set D : Matrix (Fin (k+2)) (Fin (k+2)) K := Matrix.diagonal β with hD
  set Di : Matrix (Fin (k+2)) (Fin (k+2)) K := Matrix.diagonal (fun i => (β i)⁻¹) with hDi
  set B := L * D with hB
  set C := Di * U with hC
  have hBe : ∀ i j, B i j = L i j * β j := fun i j => by simp [hB, hD, Matrix.mul_diagonal]
  have hCe : ∀ i j, C i j = (β i)⁻¹ * U i j := fun i j => by simp [hC, hDi, Matrix.diagonal_mul]
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, Matrix.diagonal_mul_diagonal]
    have : (fun i => β i * (β i)⁻¹) = fun _ => (1 : K) := funext fun i => mul_inv_cancel₀ (hβ i)
    rw [this]; exact Matrix.diagonal_one
  have hBC : B * C = L * U := by
    rw [hB, hC, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDDi, Matrix.one_mul]
  have hB0 : ∀ i j : Fin (k+2), i < j → B i j = 0 := fun i j h => by rw [hBe, hL0 i j h, zero_mul]
  have hBd : ∀ i, B i i = β i := fun i => by rw [hBe, hL1, one_mul]
  have hB2 : ∀ i j : Fin (k+2), (j : ℕ) + 1 = i → B i j ≠ 0 := fun i j h => by
    rw [hBe]; exact mul_ne_zero (hL2 i j h) (hβ j)
  have hC0 : ∀ i j : Fin (k+2), j < i → C i j = 0 := fun i j h => by rw [hCe, hU0 i j h, mul_zero]
  have hCd : ∀ i, C i i = (β i)⁻¹ := fun i => by rw [hCe, hU1, mul_one]
  have hC2 : ∀ i j : Fin (k+2), (i : ℕ) + 1 = j → C i j ≠ 0 := fun i j h => by
    rw [hCe]; exact mul_ne_zero (inv_ne_zero (hβ i)) (hU2 i j h)
  have hdetL : L.det = 1 := by
    have : L.BlockTriangular OrderDual.toDual := fun i j h => hL0 i j h
    rw [Matrix.det_of_lowerTriangular L this]; simp [hL1]
  have hdetU : U.det = 1 := by
    have : U.BlockTriangular id := fun i j h => hU0 i j h
    rw [Matrix.det_of_upperTriangular this]; simp [hU1]
  have hdetD : D.det = w ^ (k + 2) := by
    rw [hD, Matrix.det_diagonal, hβdef]; simp
  have hdetDi : Di.det = (w ^ (k + 2))⁻¹ := by
    rw [hDi, Matrix.det_diagonal, hβdef]; simp [inv_pow]
  have hdetB : B.det = w ^ (k + 2) := by rw [hB, Matrix.det_mul, hdetL, hdetD, one_mul]
  have hdetC : C.det = (w ^ (k + 2))⁻¹ := by rw [hC, Matrix.det_mul, hdetDi, hdetU, mul_one]
  have hne0 : w ^ (k + 2) ≠ 0 := pow_ne_zero _ hw
  have hBu : IsUnit B.det := by rw [hdetB]; exact isUnit_iff_ne_zero.2 hne0
  have hCu : IsUnit C.det := by rw [hdetC]; exact isUnit_iff_ne_zero.2 (inv_ne_zero hne0)
  obtain ⟨vB, hvB⟩ := isCyclicVec_lower (k+1) B hB0 hB2 (by simpa [hBd] using hpeel)
  obtain ⟨vC, hvC⟩ := isCyclicVec_upper (k+1) C hC0 hC2 (by simpa [hCd] using hpeel')
  have hvCi := isCyclicVec_inv hvC hCu
  obtain ⟨hI0, hId⟩ := ut_inv hC0 hCu
  have hcp : B.charpoly = (C⁻¹).charpoly := by
    rw [charpoly_lower B hB0, charpoly_upper (C⁻¹) hI0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hBd, hId, hCd, inv_inv]
  obtain ⟨P, hP⟩ := exists_conj_of_cyclic B (C⁻¹) vB vC hvB hvCi hcp
  have hdiagCi : ∀ i, (C⁻¹) i i = w := fun i => by rw [hId, hCd, inv_inv]
  have hBU : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hBu
  have hCiU : IsUnit (C⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact (Ring.inverse_unit hCu.unit ▸ (hCu.unit⁻¹).isUnit : _)
  set sB : GL (Fin (k+2)) K := hBU.unit with hsB
  set Ci : GL (Fin (k+2)) K := hCiU.unit with hCi
  have hsBv : (sB : Matrix (Fin (k+2)) (Fin (k+2)) K) = B := rfl
  have hCiv : (Ci : Matrix (Fin (k+2)) (Fin (k+2)) K) = C⁻¹ := rfl
  have hPgl : Ci = P * sB * P⁻¹ := Units.ext (by simpa [hsBv, hCiv] using hP)
  have hPgl' : P * sB * P⁻¹ = Ci := hPgl.symm
  have hconj : P * sB * P⁻¹ = Ci := hPgl'
  have hdd : ∀ i j : Fin (k+2), w * w ≠ 1 → B i i * B j j ≠ 1 := fun i j h => by rw [hBd, hBd]; exact h
  refine ⟨sB, P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsBv]
    exact siegel_of_lower B hB0 (fun i j => by rw [hBd, hBd]; exact hww)
  · rw [hsBv]
    exact siegel_of_upper Bᵀ (fun i j h => by simpa using hB0 j i h) (fun i j => by
      simp only [Matrix.transpose_apply]; rw [hBd, hBd]; exact hww)
  · rw [hconj, hCiv]
    exact siegel_of_upper (C⁻¹) hI0 (fun i j => by rw [hdiagCi, hdiagCi]; exact hww)
  · rw [hconj, hCiv]
    exact siegel_of_lower (C⁻¹)ᵀ (fun i j h => by simpa using hI0 j i h) (fun i j => by
      simp only [Matrix.transpose_apply]; rw [hdiagCi, hdiagCi]; exact hww)
  · rw [hconj, Units.val_mul, Matrix.coe_units_inv, hsBv, hCiv, Matrix.nonsing_inv_nonsing_inv _ hCu, hBC]

end CFSG.LeanEval.Ore
