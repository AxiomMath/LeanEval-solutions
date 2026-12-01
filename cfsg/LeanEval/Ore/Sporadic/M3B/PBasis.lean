module

public import LeanEval.Ore.Sporadic.M3B.PLetters
public import LeanEval.Ore.Sporadic.M3B.FixDim
public import LeanEval.Ore.Sporadic.MHmat.MForm

/-!
# M3B P13: 24 vectors of `L2` with invertible Gram matrix form a basis, and the action matrix
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.Monster.SpinLattice CFSG.LeanEval.Ore.M Module

/-- the Gram matrix of the basis letters -/
@[expose] def omegaMat : Matrix (Fin 24) (Fin 24) (ZMod 2) := fun i j => if omegaB i j then 1 else 0

@[expose] def omegaInvTab : List (List Bool) := [[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false]]

@[expose] def omegaInvMat : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  fun i j => if (omegaInvTab.getD i []).getD j false then 1 else 0

theorem omega_mul_inv : omegaMat * omegaInvMat = 1 := by decide +kernel

theorem omega_inv_mul : omegaInvMat * omegaMat = 1 := by decide +kernel

theorem finrank_L2 : finrank (ZMod 2) L2 = 24 := by
  rw [finrank_eq_card_basis CFSG.LeanEval.Ore.M.bTheta]; simp

theorem finrank_ker_toLin (b : Basis (Fin 24) (ZMod 2) L2) (A : Matrix (Fin 24) (Fin 24) (ZMod 2)) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.toLin b b A)) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' A)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin b b A)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [← Matrix.rank_eq_finrank_range_toLin A b b, finrank_L2] at h1
  have h3 : finrank (ZMod 2) (LinearMap.range (Matrix.toLin' A)) = A.rank := rfl
  rw [h3] at h2
  simp only [finrank_fin_fun, Fintype.card_fin] at h2
  omega

variable (v : Fin 24 → L2) (hG : ∀ i j, QuadraticMap.polarBilin qL (v i) (v j) = omegaMat i j)
include hG

theorem vlinInd : LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h1 : ∀ j, ∑ i, a i * omegaMat i j = 0 := fun j => by
    have := congrArg (fun w => QuadraticMap.polarBilin qL w (v j)) ha
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hG, smul_eq_mul,
      map_zero, LinearMap.zero_apply] at this
    exact this
  have h2 : Matrix.vecMul a omegaMat = 0 := funext fun j => h1 j
  have h3 : a = Matrix.vecMul (Matrix.vecMul a omegaMat) omegaInvMat := by
    rw [Matrix.vecMul_vecMul, omega_mul_inv, Matrix.vecMul_one]
  rw [h3, h2, Matrix.zero_vecMul]; rfl

/-- the basis -/
@[expose] noncomputable def vBasis : Basis (Fin 24) (ZMod 2) L2 :=
  basisOfLinearIndependentOfCardEqFinrank (vlinInd v hG) (by rw [finrank_L2]; simp)

theorem vBasis_apply (i : Fin 24) : vBasis v hG i = v i := by
  simp [vBasis]

/-- the action matrix of `U` on the basis `v` is `M` -/
theorem finrank_ker_action (U : L2 →ₗ[ZMod 2] L2) (M : Matrix (Fin 24) (Fin 24) (ZMod 2))
    (hU : ∀ j, U (v j) = ∑ k, M k j • v k) :
    finrank (ZMod 2) (LinearMap.ker (U - 1)) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (M - 1))) := by
  have e : U = Matrix.toLin (vBasis v hG) (vBasis v hG) M := by
    refine (vBasis v hG).ext fun j => ?_
    rw [Matrix.toLin_self, vBasis_apply]
    simp only [vBasis_apply]
    exact hU j
  have e2 : U - 1 = Matrix.toLin (vBasis v hG) (vBasis v hG) (M - 1) := by
    rw [e, map_sub, Matrix.toLin_one]
    rfl
  rw [e2]
  exact finrank_ker_toLin _ _

end CFSG.LeanEval.Ore.M3B
