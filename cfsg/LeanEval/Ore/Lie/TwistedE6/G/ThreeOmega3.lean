module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega2
public import LeanEval.Ore.Lie.TwistedE6.G.BigCellInst
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviRho

/-!
# ²E₆(3), node 1: `ω` fixes `ρ(SL₂)` pointwise
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem yy0_val' (c : Apar θ j3) :
    ((yy hθ j3 c : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single (nd 1) 1) (a3 c) := by
  change (slFixedHom θ (a := nd 1) (by decide) (vSL (show fixedFieldE6 θ from c)) :
    e6Data_valid.minGroup k) = _
  rw [slFixedHom_val, map_subtype_vSL, slE_lower]
  rfl

theorem omega_rho_fix (M : SL(2, Apar θ j3)) :
    omegaG θ * rho hθ j3 M * (omegaG θ)⁻¹ = rho hθ j3 M := by
  have h := MonoidHom.eqOn_closure (f := (MulAut.conj (omegaG θ)).toMonoidHom.comp (rho hθ j3))
    (g := rho hθ j3) (s := Set.range (uSL (K := Apar θ j3)) ∪ Set.range (vSL (K := Apar θ j3)))
    (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · change omegaG θ * xx hθ j3 a * (omegaG θ)⁻¹ = xx hθ j3 a
        apply Subtype.ext
        have := omega_conj_xm (θ := θ) (k := k) (c := a3 a) ok_1p
        have hx : ((xx hθ j3 a : fixedGroup k θ) : e6Data_valid.minGroup k) =
            e6Data_valid.xm k (Pi.single (nd 1) 1) (a3 a) := xx0_val hθ a
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hx]
        exact this
      · change omegaG θ * yy hθ j3 a * (omegaG θ)⁻¹ = yy hθ j3 a
        apply Subtype.ext
        have := omega_conj_xm (θ := θ) (k := k) (c := a3 a) ok_1m
        have hx : ((yy hθ j3 a : fixedGroup k θ) : e6Data_valid.minGroup k) =
            e6Data_valid.xm k (-Pi.single (nd 1) 1) (a3 a) := yy0_val' hθ a
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hx]
        exact this)
  rw [A.sl2_closure_uv] at h
  simpa using h (Subgroup.mem_top M)

end CFSG.LeanEval.Ore.TwistedE6Core
