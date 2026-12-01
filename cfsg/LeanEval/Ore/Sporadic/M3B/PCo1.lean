module

public import LeanEval.Ore.Sporadic.M3B.PCo1Data
public import LeanEval.Ore.Sporadic.M3B.PTheta
public import LeanEval.Ore.Sporadic.M3B.PBasis
import all CFSG.Monster.Existence.Co1Bridge

/-!
# M3B P13: centralizers in `Co1` of the elements of the classes 3A (fixed space 0) and 3C (fixed space 6)

* `Uh` is `theta ∘ (matrix of θ h) ∘ theta⁻¹` (`Uh_apply`);
* an element `c` with `c³ = 1` and no non-zero fixed vector is conjugate to the representative 72, hence
  `|C(c)| ≤ 1345036492800`; with a fixed space of dimension 6 it is conjugate to the representative 51,
  `|C(c)| ≤ 12597120`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Matrix Module CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Existence.Co1Bridge CFSG.Monster.SpinLattice
  CFSG.Monster.VisQuot CFSG.Monster.VisCert CFSG.Monster.ScalarKernel CFSG.Blueprint
  CFSG.LeanEval.Ore.M CFSG.LeanEval.Ore.Co1S

local notation "Mt" => Matrix (Fin 24) (Fin 24) (ZMod 2)

/-- the matrix of `c ∈ Co1` -/
@[expose] noncomputable def Xm (c : NativeSporadic.Co1) : Mt := ((epsC c : GL (Fin 24) (ZMod 2)) : Mt)

theorem coe_jEquivHvis (j : J24) : ((jEquivHvis j : Hvis) : GLV) = conjHom (j : GL (Fin 24) (ZMod 2)) := by
  first
    | rfl
    | simp [jEquivHvis, Subgroup.coe_equivMapOfInjective_apply]

theorem Uh_apply (h : HmatG) (v : L2) :
    Uh h v = theta (Xm (thetaM h) *ᵥ theta.symm v) := by
  have h1 : Uh h v =
      (conjHom ((co1EquivJ24 (thetaM h) : J24) : GL (Fin 24) (ZMod 2)) : L2 →ₗ[ZMod 2] L2) v := by
    show (((co1EquivHvis (thetaM h) : Hvis) : GLV) : L2 →ₗ[ZMod 2] L2) v = _
    exact congrArg (fun g : GLV => (g : L2 →ₗ[ZMod 2] L2) v) (coe_jEquivHvis (co1EquivJ24 (thetaM h)))
  rw [h1, conjHom_apply, co1EquivJ24_val]
  rfl

theorem finrank_ker_Uh (h : HmatG) :
    finrank (ZMod 2) (LinearMap.ker (Uh h - 1)) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm (thetaM h) - 1))) := by
  have e : LinearMap.ker (Uh h - 1) =
      Submodule.map theta.toLinearMap (LinearMap.ker (Matrix.toLin' (Xm (thetaM h) - 1))) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Submodule.mem_map, Uh_apply,
      Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, LinearEquiv.coe_coe]
    constructor
    · intro hv
      refine ⟨theta.symm v, ?_, by simp⟩
      have := sub_eq_zero.1 hv
      rw [sub_eq_zero]
      have h2 := congrArg theta.symm this
      simpa using h2
    · rintro ⟨w, hw, rfl⟩
      have := sub_eq_zero.1 hw
      rw [sub_eq_zero]
      simp [this]
  rw [e]
  exact LinearEquiv.finrank_map_eq theta _

end CFSG.LeanEval.Ore.M3B
