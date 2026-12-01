module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Levi
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Mem

/-!
# `ψ(LowerUT)`, `ψ(UpperUT)` are the weight-0 negative / positive A₂ root groups (route P, ²E₆ Levi)

`psi_t20_val`, `psi_t02_val`: `ψ` of the corner transvections as twisted root elements of
`±(α₂+α₃)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem isRoot_negAC : IsRoot .E6 (-Pi.single nC 1 + -Pi.single nA 1 : Fin (Tag.rank .E6) → ℤ) := by
  rw [← mem_e6L_iff]; decide +kernel

theorem isRoot_posAC : IsRoot .E6 (Pi.single nA 1 + Pi.single nC 1 : Fin (Tag.rank .E6) → ℤ) := by
  rw [← mem_e6L_iff]; decide +kernel

theorem phi_t20 (d : k) : (phi (tv 2 0 (by decide) d) : e6Data_valid.minGroup k) =
    e6Data_valid.xm k (-Pi.single nC 1 + -Pi.single nA 1)
      ((e6Data_valid.commSign k (-Pi.single nC 1) (-Pi.single nA 1) : k) * d * 1) := by
  rw [← comm_t20, map_commutatorElement, phi_t21, phi_t10]
  exact e6Data_valid.commutator_xm_commSign k (isRoot_neg_single _ _) (isRoot_neg_single _ _)
    (by decide) isRoot_negAC d 1

theorem phi_t02 (d : k) : (phi (tv 0 2 (by decide) d) : e6Data_valid.minGroup k) =
    e6Data_valid.xm k (Pi.single nA 1 + Pi.single nC 1)
      ((e6Data_valid.commSign k (Pi.single nA 1) (Pi.single nC 1) : k) * d * 1) := by
  rw [← comm_t02, map_commutatorElement, phi_t01, phi_t12]
  exact e6Data_valid.commutator_xm_commSign k (.basis _) (.basis _) (by decide) isRoot_posAC d 1

theorem psi_t20_val (d : k) :
    ((psiLevi θ hθ (tv 2 0 (by decide) d) : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single nC 1 + -Pi.single nA 1)
        ((e6Data_valid.commSign k (-Pi.single nC 1) (-Pi.single nA 1) : k) * d * 1) *
      e6Data_valid.xm k (TwistedE6.rho (-Pi.single nC 1 + -Pi.single nA 1))
        ((twistSign (-Pi.single nC 1 + -Pi.single nA 1) : k) *
          θ ((e6Data_valid.commSign k (-Pi.single nC 1) (-Pi.single nA 1) : k) * d * 1)) := by
  rw [psi_val, phi_t20, sigma_xm θ isRoot_negAC]

theorem psi_t02_val (d : k) :
    ((psiLevi θ hθ (tv 0 2 (by decide) d) : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single nA 1 + Pi.single nC 1)
        ((e6Data_valid.commSign k (Pi.single nA 1) (Pi.single nC 1) : k) * d * 1) *
      e6Data_valid.xm k (TwistedE6.rho (Pi.single nA 1 + Pi.single nC 1))
        ((twistSign (Pi.single nA 1 + Pi.single nC 1) : k) *
          θ ((e6Data_valid.commSign k (Pi.single nA 1) (Pi.single nC 1) : k) * d * 1)) := by
  rw [psi_val, phi_t02, sigma_xm θ isRoot_posAC]

end CFSG.LeanEval.Ore.TwistedE6Core
