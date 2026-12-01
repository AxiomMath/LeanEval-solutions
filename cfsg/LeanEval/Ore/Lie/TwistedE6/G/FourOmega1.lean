module

public import LeanEval.Ore.Lie.TwistedE6.G.FourOmega0
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Torus

/-!
# ²E₆(4): `ω_β` commutes with `su6Hom` and inverts the node-0 central torus element
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k}

variable (θ) in
/-- `ω_β` -/
@[expose] def omegaB : fixedGroup k θ := Nw θ sbWord

theorem val_omegaB [Finite k] : ((omegaB θ : fixedGroup k θ) : e6Data_valid.minGroup k) = Om k sbE := by
  rw [omegaB, val_Nw, flatMap_sb]

theorem Om_conj_xm {l : List (Fin (Tag.rank .E6))} {i : Fin (Tag.rank .E6)} {ε : Bool}
    (h : ConjOK l i ε i ε 1) (c : k) :
    Om k l * e6Data_valid.xm k (sgnRoot i ε) c * (Om k l)⁻¹ = e6Data_valid.xm k (sgnRoot i ε) c := by
  rw [mul_inv_eq_iff_eq_mul, Om_xm h]
  simp

theorem omegaB_conj_node (i : Fin 5) (ε : Bool) (c : k) :
    Om k sbE * e6Data_valid.xm k (sgnRoot (su6Node i) ε) c * (Om k sbE)⁻¹ =
      e6Data_valid.xm k (sgnRoot (su6Node i) ε) c := by
  cases ε <;> fin_cases i
  · exact Om_conj_xm okB_5m c
  · exact Om_conj_xm okB_4m c
  · exact Om_conj_xm okB_3m c
  · exact Om_conj_xm okB_2m c
  · exact Om_conj_xm okB_0m c
  · exact Om_conj_xm okB_5p c
  · exact Om_conj_xm okB_4p c
  · exact Om_conj_xm okB_3p c
  · exact Om_conj_xm okB_2p c
  · exact Om_conj_xm okB_0p c

theorem omegaB_su6phi (g : SL(6, k)) :
    Om k sbE * su6phi k g * (Om k sbE)⁻¹ = su6phi k g := by
  have hall : MonoidHom.eqLocus ((MulAut.conj (Om k sbE)).toMonoidHom.comp (su6phi k)) (su6phi k) = ⊤ := by
    refine eq_top_of_simple _ fun i c => ⟨?_, ?_⟩
    · change Om k sbE * su6phi k _ * (Om k sbE)⁻¹ = su6phi k _
      rw [su6phi_upper]
      exact omegaB_conj_node i true c
    · change Om k sbE * su6phi k _ * (Om k sbE)⁻¹ = su6phi k _
      rw [su6phi_lower]
      exact omegaB_conj_node i false c
  have hg : g ∈ MonoidHom.eqLocus ((MulAut.conj (Om k sbE)).toMonoidHom.comp (su6phi k)) (su6phi k) := by
    rw [hall]; exact Subgroup.mem_top g
  exact hg

end CFSG.LeanEval.Ore.TwistedE6Core
