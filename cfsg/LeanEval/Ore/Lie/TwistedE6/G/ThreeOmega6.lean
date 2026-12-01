module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega5
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Comm

/-!
# ²E₆(3), node 1: `ω ψ(g) ω⁻¹ = ψ(alphaSL g)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem conj_pair {G : Type*} [Group G] (w A B A' B' : G) (h1 : w * A * w⁻¹ = A') (h2 : w * B * w⁻¹ = B') :
    w * (A * B) * w⁻¹ = A' * B' := by
  rw [← h1, ← h2]; group

theorem omega_psi_t01 (c : k) :
    omegaG θ * psiLevi θ hθ (tv 0 1 (by decide) c) * (omegaG θ)⁻¹ =
      psiLevi θ hθ (tv 1 2 (by decide) (θ c)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, psi_t01 θ hθ c, psi_t12 θ hθ (θ c), hθ c]
  have h1 := omega_conj_xm (θ := θ) (k := k) (c := c) ok_0p
  have h2 := omega_conj_xm (θ := θ) (k := k) (c := θ c) ok_5p
  have h3 := xm_comm (k := k) com_42p c (θ c)
  refine (conj_pair _ _ _ _ _ h1 h2).trans ?_
  exact h3

theorem omega_psi_t10 (c : k) :
    omegaG θ * psiLevi θ hθ (tv 1 0 (by decide) c) * (omegaG θ)⁻¹ =
      psiLevi θ hθ (tv 2 1 (by decide) (θ c)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, psi_t10 θ hθ c, psi_t21 θ hθ (θ c), hθ c]
  have h1 := omega_conj_xm (θ := θ) (k := k) (c := c) ok_0m
  have h2 := omega_conj_xm (θ := θ) (k := k) (c := θ c) ok_5m
  have h3 := xm_comm (k := k) com_42m c (θ c)
  refine (conj_pair _ _ _ _ _ h1 h2).trans ?_
  exact h3

theorem omega_psi_t12 (c : k) :
    omegaG θ * psiLevi θ hθ (tv 1 2 (by decide) c) * (omegaG θ)⁻¹ =
      psiLevi θ hθ (tv 0 1 (by decide) (θ c)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, psi_t12 θ hθ c, psi_t01 θ hθ (θ c), hθ c]
  have h1 := omega_conj_xm (θ := θ) (k := k) (c := c) ok_2p
  have h2 := omega_conj_xm (θ := θ) (k := k) (c := θ c) ok_4p
  have h3 := xm_comm (k := k) com_50p c (θ c)
  refine (conj_pair _ _ _ _ _ h1 h2).trans ?_
  exact h3

theorem omega_psi_t21 (c : k) :
    omegaG θ * psiLevi θ hθ (tv 2 1 (by decide) c) * (omegaG θ)⁻¹ =
      psiLevi θ hθ (tv 1 0 (by decide) (θ c)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, psi_t21 θ hθ c, psi_t10 θ hθ (θ c), hθ c]
  have h1 := omega_conj_xm (θ := θ) (k := k) (c := c) ok_2m
  have h2 := omega_conj_xm (θ := θ) (k := k) (c := θ c) ok_4m
  have h3 := xm_comm (k := k) com_50m c (θ c)
  refine (conj_pair _ _ _ _ _ h1 h2).trans ?_
  exact h3

theorem omega_psi_act (g : SL(3, k)) :
    omegaG θ * psiLevi θ hθ g * (omegaG θ)⁻¹ = psiLevi θ hθ (alphaSL θ g) := by
  have h := MonoidHom.eqOn_closure (f := (MulAut.conj (omegaG θ)).toMonoidHom.comp (psiLevi θ hθ))
    (g := (psiLevi θ hθ).comp (alphaHom θ)) (s := Gen4 k)
    (by
      intro g hg
      obtain ⟨c, h | h | h | h⟩ := hg
      · rw [h]
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          alphaHom_apply, alphaSL_tv01]
        exact omega_psi_t01 hθ c
      · rw [h]
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          alphaHom_apply, alphaSL_tv10]
        exact omega_psi_t10 hθ c
      · rw [h]
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          alphaHom_apply, alphaSL_tv12]
        exact omega_psi_t12 hθ c
      · rw [h]
        simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          alphaHom_apply, alphaSL_tv21]
        exact omega_psi_t21 hθ c)
  rw [closure_Gen4] at h
  exact h (Subgroup.mem_top g)

end CFSG.LeanEval.Ore.TwistedE6Core
