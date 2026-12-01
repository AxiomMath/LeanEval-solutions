module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega4

/-!
# ²E₆(3), node 1: commutation of simple root operators, and `ω ψ(g) ω⁻¹ = ψ(alphaSL g)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

section Comm

variable {k : Type} [Field k]

/-- one root-operator step on basis indices -/
@[expose] def Rstep (i : Fin (Tag.rank .E6)) (ε : Bool) (a : Fin e6Data.d) : Option (Fin e6Data.d) :=
  if e6Data.wt a i = wtReq ε then some (sR i a) else none

@[expose] def ComOK (i j : Fin (Tag.rank .E6)) (ε ε2 : Bool) : Prop :=
  ∀ a : Fin e6Data.d, (Rstep j ε2 a).bind (Rstep i ε) = (Rstep i ε a).bind (Rstep j ε2)

instance (i j ε ε2) : Decidable (ComOK i j ε ε2) := by unfold ComOK; infer_instance

theorem rootOp_comm {i j : Fin (Tag.rank .E6)} {ε ε2 : Bool} (h : ComOK i j ε ε2) :
    e6Data.rootOp k (sgnRoot i ε) * e6Data.rootOp k (sgnRoot j ε2) =
      e6Data.rootOp k (sgnRoot j ε2) * e6Data.rootOp k (sgnRoot i ε) := by
  refine ext_single fun a => ?_
  have ha := h a
  unfold Rstep at ha
  rw [Module.End.mul_apply, Module.End.mul_apply, rootOp_sgn_apply, rootOp_sgn_apply]
  by_cases c1 : e6Data.wt a i = wtReq ε <;> by_cases c2 : e6Data.wt a j = wtReq ε2 <;>
  by_cases d1 : e6Data.wt (sR j a) i = wtReq ε <;> by_cases d2 : e6Data.wt (sR i a) j = wtReq ε2 <;>
  simp [c1, c2, d1, d2, rootOp_sgn_apply] at ha ⊢ <;> simp [ha]

theorem xm_comm {i j : Fin (Tag.rank .E6)} {ε ε2 : Bool} (h : ComOK i j ε ε2) (c d : k) :
    e6Data_valid.xm k (sgnRoot i ε) c * e6Data_valid.xm k (sgnRoot j ε2) d =
      e6Data_valid.xm k (sgnRoot j ε2) d * e6Data_valid.xm k (sgnRoot i ε) c := by
  apply e6Data_valid.endo_injective
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
  have hr : Commute (e6Data.rootOp k (sgnRoot i ε)) (e6Data.rootOp k (sgnRoot j ε2)) :=
    rootOp_comm (k := k) h
  have hAB : Commute (c • e6Data.rootOp k (sgnRoot i ε)) (d • e6Data.rootOp k (sgnRoot j ε2)) :=
    (hr.smul_left c).smul_right d
  have : Commute (1 + c • e6Data.rootOp k (sgnRoot i ε)) (1 + d • e6Data.rootOp k (sgnRoot j ε2)) := by
    refine Commute.add_left ?_ ?_ <;> refine Commute.add_right ?_ ?_ <;>
      first | exact Commute.one_left _ | exact Commute.one_right _ | exact hAB
  exact this.eq

end Comm

theorem com_42p : ComOK 4 2 true true := by decide +kernel
theorem com_42m : ComOK 4 2 false false := by decide +kernel
theorem com_50p : ComOK 5 0 true true := by decide +kernel
theorem com_50m : ComOK 5 0 false false := by decide +kernel


end CFSG.LeanEval.Ore.TwistedE6Core
