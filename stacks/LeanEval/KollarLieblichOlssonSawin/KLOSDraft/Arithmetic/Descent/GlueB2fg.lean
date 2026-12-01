module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueSP
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2fgSM
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWE2b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel

set_option maxSynthPendingDepth 3

/-!
# G3-B2' over a finitely generated field `k₁`

`exists_picMorphism_fg`: a family `𝓛` of degree-`0` line bundles on `T_{k₁} ×_{k₁} V`
(`V = Spec Rr` a smooth, geometrically integral `k₁`-variety, `k₁/k` finitely generated) defines
a point `s ∈ J(S)`, `S = (k₁ ⊗_k A') ⊗_{k₁} Rr`, i.e. a morphism `ψ : V × U_{k₁} ⟶ J_{k₁}`, whose
specialisation at every essentially-finite-type field point `θ : S → L` is the Abel–Jacobi image
`aj(𝓛|_{T_θ})` of `ModelAJ`.  In particular `ψ(ρ, β) = aj(𝓛_ρ|_{T_β})` for `ρ ∈ V(L)`, `L/k₁`
finitely generated.  Proof plan: `ModelAJ` at the generic point of `V × U` (essentially finite type),
spread to a rational map `V × U ⇢ J` on a dense open, extend by `KLOS.AV.weil_extension`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {f : k[X]}

/-- **Leaf SM.** The test ring `(k₁ ⊗_k A') ⊗_{k₁} Rr` is a domain and smooth over `k₁`. -/
theorem testRing_domain_smooth (k₁ : Type u) [Field k₁] [Algebra k k₁] [Algebra.EssFiniteType k k₁]
    (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr] [IsDomain Rr] [Algebra.Smooth k₁ Rr]
    [Algebra.IsGeometricallyIntegral k₁ Rr] (hf : f ≠ 0) :
    IsDomain (testRing (f := f) k₁ Rr) ∧ Nonempty (Algebra.Smooth k₁ (testRing (f := f) k₁ Rr)) :=
  ⟨testRing_isDomain' f k₁ Rr hf, ⟨testRing_smooth f k₁ Rr⟩⟩

/-- The composite `A' → S → Frac S` is essentially of finite type. -/
theorem testRing_essFT (k₁ : Type u) [Field k₁] [Algebra k k₁] [Algebra.EssFiniteType k k₁]
    (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr] [IsDomain Rr] [Algebra.Smooth k₁ Rr]
    [IsDomain (testRing (f := f) k₁ Rr)] :
    EssFT ((algebraMap (testRing (f := f) k₁ Rr)
        (FractionRing (testRing (f := f) k₁ Rr))).comp (psiS (f := f) k₁ Rr)) :=
  testRing_essFT' f k₁ Rr

/-- **B2' (finitely generated version).** -/
theorem exists_picMorphism_fg [CharZero k] {π : T ⟶ U} (c : Chart (j ≫ P1.toSpec k) f)
    [IsDomain (Localization.Away f)] {J : Over (Spec (CommRingCat.of (Localization.Away f)))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c π J) (hf : f ≠ 0)
    (k₁ : Type u) [Field k₁] [Algebra k k₁] [Algebra.EssFiniteType k k₁]
    (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr] [IsDomain Rr] [Algebra.Smooth k₁ Rr]
    [Algebra.IsGeometricallyIntegral k₁ Rr]
    (𝓛 : (famScheme (j := j) k₁ Rr π).picardGroup)
    (hdeg : pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛 ∈ famDegZero c π (psiS (f := f) k₁ Rr)) :
    ∃ s : PtsAt J (psiS (f := f) k₁ Rr),
      ∀ {L : Type u} [Field L] (θ : testRing (f := f) k₁ Rr →+* L)
        (hθ : EssFT (θ.comp (psiS (f := f) k₁ Rr))),
        PtsAt.map J θ rfl s =
          M.aj (θ.comp (psiS (f := f) k₁ Rr)) hθ (Multiplicative.ofAdd
            ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr) θ)
                (pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛),
              mem_picDegZero_of_famDegZero' c π _ hdeg θ⟩) := by
  have h1 := testRing_domain_smooth (f := f) k₁ Rr hf
  have hdom : IsDomain (testRing (f := f) k₁ Rr) := h1.1
  have hsm : Algebra.Smooth k₁ (testRing (f := f) k₁ Rr) := h1.2.some
  haveI := hdom
  haveI := hsm
  have hess := testRing_essFT (f := f) k₁ Rr
  let a : testRing (f := f) k₁ Rr →+* FractionRing (testRing (f := f) k₁ Rr) := algebraMap _ _
  let x := pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛
  let t := M.aj (a.comp (psiS (f := f) k₁ Rr)) hess (Multiplicative.ofAdd
      ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr) a) x,
        mem_picDegZero_of_famDegZero' c π _ hdeg a⟩)
  have hex := relWeil_testRing (f := f) (J := J) k₁ Rr hf t
  refine ⟨hex.choose, fun θ hθ => ?_⟩
  haveI : IsRegularRing (testRing (f := f) k₁ Rr) := isRegularRing_of_smooth_field k₁ _
  exact spec_of_generic_of_ajFam c M k₁ Rr (testRing_essSmooth (f := f) k₁ Rr).1 𝓛 hdeg hex.choose
    (fun _ => hex.choose_spec) θ hθ

end KLOS.Descent

end
