module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueSP
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2fgSM
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWEMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel

set_option maxSynthPendingDepth 3

/-!
# G3-B2' over an algebraically closed field `k₁` (generalised base)

`exists_picMorphism_fg`: a family `𝓛` of degree-`0` line bundles on `T_{k₁} ×_{k₁} V`
(`V = Spec Rr` a smooth, geometrically integral `k₁`-variety, `k₁/k` finitely generated and
algebraically closed, i.e. `k₁ = k` in the application `E0`) defines a point `s ∈ J(S)`,
`S = (k₁ ⊗_k Ab) ⊗_{k₁} Rr`, whose specialisation at every essentially-finite-type field point
`θ : S → L` is the Abel–Jacobi image `aj(𝓛|_{T_θ})` of `ModelAJ`.
Proof: `ModelAJ` at the generic point of `S`, extended by the relative Weil extension
`relWeil_testRing_closed` (the descent `K̄ → K` of the original is not needed, `k₁` being closed).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec.G.R2
open KLOS.Neron.Spec (PtsAt picDegZero EssFT)
open KLOS.Neron.Spec.G
open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- **B2' (finitely generated, algebraically closed version).** -/
theorem exists_picMorphism_fg [CharZero k] {π : T ⟶ U} (c : Chart (j ≫ cb) Ab)
    {J : Over (Spec (CommRingCat.of Ab))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c π J)
    (k₁ : Type u) [Field k₁] [IsAlgClosed k₁] [Algebra k k₁] [Algebra.EssFiniteType k k₁]
    [IsDomain (k₁ ⊗[k] Ab)] [Algebra.Smooth k₁ (k₁ ⊗[k] Ab)] [WE2.DimLE1 k Ab]
    (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr] [IsDomain Rr] [Algebra.Smooth k₁ Rr]
    [Algebra.IsGeometricallyIntegral k₁ Rr]
    (𝓛 : (famScheme (j := j) (cb := cb) k₁ Rr π).picardGroup)
    (hdeg : pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛 ∈
      famDegZero c π (psiS (k := k) (Ab := Ab) k₁ Rr)) :
    ∃ s : PtsAt J (psiS (k := k) (Ab := Ab) k₁ Rr),
      ∀ {L : Type u} [Field L] (θ : testRing (k := k) (Ab := Ab) k₁ Rr →+* L)
        (hθ : EssFT (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr))),
        PtsAt.map J θ rfl s =
          M.aj (θ.comp (psiS (k := k) (Ab := Ab) k₁ Rr)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (k := k) (Ab := Ab) k₁ Rr) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛),
              mem_picDegZero_of_famDegZero' c π _ hdeg θ⟩) := by
  haveI : IsDomain (testRing (k := k) (Ab := Ab) k₁ Rr) := testRing_isDomain' (Ab := Ab) k₁ Rr
  haveI : Algebra.Smooth k₁ (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    testRing_smooth (Ab := Ab) k₁ Rr
  have hess := testRing_essFT' (k := k) (Ab := Ab) k₁ Rr
  let a : testRing (k := k) (Ab := Ab) k₁ Rr →+*
      FractionRing (testRing (k := k) (Ab := Ab) k₁ Rr) := algebraMap _ _
  let x := pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛
  let t := M.aj (a.comp (psiS (k := k) (Ab := Ab) k₁ Rr)) hess (Multiplicative.ofAdd
      ⟨pullbackPicardHom (fibreMap c π (psiS (k := k) (Ab := Ab) k₁ Rr) a) x,
        mem_picDegZero_of_famDegZero' c π _ hdeg a⟩)
  have hex := relWeil_testRing_closed (k := k) (Ab := Ab) (J := J) k₁ Rr t
  refine ⟨hex.choose, fun θ hθ => ?_⟩
  haveI : IsRegularRing (testRing (k := k) (Ab := Ab) k₁ Rr) :=
    isRegularRing_of_smooth_field k₁ _
  exact spec_of_generic_of_ajFam c M k₁ Rr (testRing_essSmooth (Ab := Ab) k₁ Rr).1 𝓛 hdeg
    hex.choose (fun _ => hex.choose_spec) θ hθ

end KLOS.Descent.G

end
