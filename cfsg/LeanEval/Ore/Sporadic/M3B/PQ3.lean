module

public import LeanEval.Ore.Sporadic.M3B.PQ1
public import LeanEval.Ore.Sporadic.M3B.PQ2

/-!
# M3B P13: the Gram matrix of all `vv k` and the fixed space of `U_h`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.Monster.SpinLattice CFSG.LeanEval.Ore.M CFSG.Monster.Generated CFSG.AGLEmbedding.Norton.MON5_7 Module

theorem omegaMat_T : omegaMat.transpose = omegaMat := by decide +kernel

theorem omegaMat_diag' : Matrix.diag omegaMat = 0 := by decide +kernel

theorem omegaMat_symm (i j : Fin 24) : omegaMat i j = omegaMat j i := by
  have := congrFun (congrFun omegaMat_T i) j
  exact this.symm

theorem omegaMat_diag (i : Fin 24) : omegaMat i i = 0 := by
  have := congrFun omegaMat_diag' i
  exact this

theorem gram_all (i j : Fin 24) :
    QuadraticMap.polarBilin qL (vv i) (vv j) = omegaMat i j := by
  rcases lt_trichotomy i j with h | h | h
  · exact gram_lt i j h
  · subst h
    rw [omegaMat_diag]
    show QuadraticMap.polar qL (vv i) (vv i) = 0
    rw [QuadraticMap.polar_self]
    rw [two_smul]
    exact CharTwo.add_self_eq_zero _
  · rw [omegaMat_symm]
    show QuadraticMap.polar qL (vv i) (vv j) = _
    rw [QuadraticMap.polar_comm]
    exact gram_lt j i h

/-- the basis `vv` of `L2` -/
@[expose] noncomputable def vvBasis : Basis (Fin 24) (ZMod 2) L2 :=
  vBasis (fun k : Fin 24 => vv k) gram_all

/-- fixed space of `U_h` in terms of the action matrix -/
theorem finrank_ker_Uh_eq (h : HmatG) (M : List (List Bool)) (eps : List Bool)
    (hk : ∀ j < 24, (h : Gmat) * gw (rLet j) = gw (actWord M eps j) * (h : Gmat)) :
    finrank (ZMod 2) (LinearMap.ker (Uh h - 1)) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Mmat M - 1))) :=
  finrank_ker_action (fun k : Fin 24 => vv k) gram_all (Uh h) (Mmat M)
    (fun j => Uh_vv M eps h hk j)

end CFSG.LeanEval.Ore.M3B
