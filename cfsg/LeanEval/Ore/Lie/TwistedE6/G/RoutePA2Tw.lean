module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Mem
public import CFSG.LieType.Steinberg.TwistedE6.Fixed
public import CFSG.LieType.Steinberg.TwistedE6.Local

/-!
# Twisted A₂: `ψ = φ · σ(φ) : SL₃(k) → fixedGroup k θ` (route P, ²E₆ Levi)

`φ` is the A₂ on E₆ nodes `0, 2`; its `σ`-image is the A₂ on nodes `5, 4`, and the two commute.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k]

/-- `φ : SL₃(k) →* minGroup k`, the A₂ on E₆ nodes `0, 2` -/
@[expose] def phi : SL(3, k) →* e6Data_valid.minGroup k :=
  (phiU k).codRestrict _ phiU_mem_minGroup

theorem phi_val (g : SL(3, k)) : ((phi g : e6Data_valid.minGroup k) : (Module.End k (Fin e6Data.d →₀ k))ˣ) =
    phiU k g := rfl

theorem endo_phi (g : SL(3, k)) : e6Data_valid.endo k (phi g) = phi0Op k g := rfl

theorem phi_t01 (c : k) : phi (tv 0 1 (by decide) c) = e6Data_valid.xm k (Pi.single nA 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_phi, phi0_t01, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_upper k _ c

theorem phi_t10 (c : k) : phi (tv 1 0 (by decide) c) = e6Data_valid.xm k (-Pi.single nA 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_phi, phi0_t10, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_lower k _ c

theorem phi_t12 (c : k) : phi (tv 1 2 (by decide) c) = e6Data_valid.xm k (Pi.single nC 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_phi, phi0_t12, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_upper k _ c

theorem phi_t21 (c : k) : phi (tv 2 1 (by decide) c) = e6Data_valid.xm k (-Pi.single nC 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_phi, phi0_t21, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_lower k _ c

end CFSG.LeanEval.Ore.TwistedE6Core
