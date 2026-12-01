module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.GSettingAPI

set_option maxSynthPendingDepth 3

/-!
# Néron's specialization theorem, generalised base: the generic fibre (cf. `Neron/Nodes.lean`)

`genericFibre h` etc. for `h : GSetting k Cb U T cb j π`.  The torsion statement `ker_genericFibre`
is not ported (false for a general base curve); see `GSetting.exists_pullback_of_ker`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open KLOS.Descent.Lnt

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

/-- The generic fibre `T_η` where `η` is the generic point of `U`. -/
def genericFibre (h : GSetting k Cb U T cb j π) : Scheme.{u} :=
  haveI := h.isIntegral_U
  pullback π (U.fromSpecStalk (genericPoint U))

/-- The inclusion of the generic fibre `T_η ⟶ T` where `η` is the generic point of `U`. -/
def genericFibreι (h : GSetting k Cb U T cb j π) : genericFibre h ⟶ T :=
  pullback.fst _ _

/-- The structure morphism of the generic fibre to `Spec K(U)`. -/
def genericFibreπ (h : GSetting k Cb U T cb j π) :
    genericFibre h ⟶ Spec (.of (@Scheme.functionField U h.irreducibleSpace)) :=
  pullback.snd _ _

/-- The generic fibre is a smooth projective curve with geometrically connected fibres over the
function field of `U`. -/
theorem genericFibre_setting (h : GSetting k Cb U T cb j π) :
    SmoothOfRelativeDimension 1 (genericFibreπ h) ∧ IsProjectiveMorphism (genericFibreπ h) ∧
      GeomConnectedFibres (genericFibreπ h) := by
  haveI := h.irreducibleSpace
  haveI := h.isIntegral_U
  refine ⟨?_, ?_, ?_⟩
  · haveI := h.smooth
    exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  · exact h.projective.baseChange _
  · intro L _ y
    haveI : ConnectedSpace ((pullback π (y ≫ U.fromSpecStalk (genericPoint U)) : Scheme.{u}) : Type u) :=
      h.connected L _
    let e := Scheme.homeoOfIso (pullbackLeftPullbackSndIso π (U.fromSpecStalk (genericPoint U)) y)
    exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous

end KLOS.Neron.Spec.G

end
