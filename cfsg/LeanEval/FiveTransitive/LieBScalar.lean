module

public import LeanEval.FiveTransitive.SiegelClass
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import LeanEval.FiveTransitive.LieDForms

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open Matrix CFSG.Open
open scoped commutatorElement

/-- The only scalar in `Ω(2n+1,K)` (K of characteristic `≠ 2`, in the stated model) is `1`. -/
theorem omegaOdd_scalar_eq_one {K : Type} [Field K] (n : ℕ)
    {A : GL (Fin n ⊕ Fin n ⊕ Unit) K}
    (hΩ : A ∈ StatedOmega (ι := Fin n ⊕ Fin n ⊕ Unit) (K := K) (StatedQuadOdd n K))
    (hs : A ∈ StatedScalars (Fin n ⊕ Fin n ⊕ Unit) K) : A = 1 := by
  classical
  obtain ⟨u, rfl⟩ := hs
  have hcoe : ⇑(CFSG.LieType.Universal.Spin.quadOdd n K) = StatedQuadOdd n K :=
    CFSG.LieType.Universal.Spin.coe_quadOdd (n := n) (K := K)
  rw [← hcoe, statedOmega_eq] at hΩ
  have hiso := omega_le_iso (CFSG.LieType.Universal.Spin.quadOdd n K) hΩ
  have hdet : (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n ⊕ Unit) u)) = 1 := by
    have hker : ⁅isoSub (CFSG.LieType.Universal.Spin.quadOdd n K),
        isoSub (CFSG.LieType.Universal.Spin.quadOdd n K)⁆ ≤
        (Matrix.GeneralLinearGroup.det (n := Fin n ⊕ Fin n ⊕ Unit) (R := K)).ker := by
      rw [Subgroup.commutator_le]
      intro g _ h _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact (commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _))
    exact hker hΩ
  have hd2 : (u : K) ^ (2 * n + 1) = 1 := by
    have := congrArg Units.val hdet
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at this
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
    have e : n + (n + 1) = 2 * n + 1 := by omega
    simpa [e] using this
  have hu2 : (u : K) ^ 2 = 1 := by
    have h1 := hiso (Pi.single (Sum.inr (Sum.inr ())) 1)
    rw [scalar_mulVec, QuadraticMap.map_smul] at h1
    have hq : CFSG.LieType.Universal.Spin.quadOdd n K (Pi.single (Sum.inr (Sum.inr ())) 1) = 1 := by
      rw [CFSG.LieType.Universal.Spin.quadOdd_apply]
      simp [Pi.single_apply]
    rw [hq] at h1
    simpa [sq] using h1
  have hu1 : (u : K) = 1 := by
    have : (u : K) ^ (2 * n + 1) = ((u : K) ^ 2) ^ n * u := by rw [← pow_mul, ← pow_succ]
    rw [this, hu2, one_pow, one_mul] at hd2
    exact hd2
  have : u = 1 := Units.ext hu1
  rw [this, map_one]

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
