module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.ODMap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.ModIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.LocalGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.GenAlg
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible

set_option maxSynthPendingDepth 3

/-!
# Pullback of `𝒪(E)` along a morphism with compatible local generators (generic leaf)

`𝒪(E)` is the sheaf `U ↦ {h ∈ K : ord_Z h + E(Z) ≥ 0}` (`KLOS.OD`).  If `g : U → Γ` is a morphism
from an open subscheme `U ⊂ X`, compatible with a field map `ι : K(Γ) → K(X)` (stalkwise), and
`E_Γ`, `E_X` have *common local generators* (`E_Γ = -div h` near `g x`, `E_X = -div(ι h)` near `x`),
then `ι_U^* 𝒪_X(E_X) ≅ g^* 𝒪_Γ(E_Γ)`.

Mathematical proof: locally `𝒪_Γ(E_Γ) ≅ 𝒪_Γ·h`, so `g^*𝒪_Γ(E_Γ)` is free of rank one on `g^*h`, and
`𝒪_X(E_X)|_W ≅ 𝒪_W·ι(h)`; the two trivializations differ on overlaps by `ι(h'/h) = g^#(h'/h)`
(units), so the local isomorphisms `g^* h ↦ ι h` glue.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X Γ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ]

theorem OD_pullback_iso_of_localGenerators (U : X.Opens) (g : U.toScheme ⟶ Γ)
    (ιf : Γ.functionField →+* X.functionField)
    (hcompat : ∀ w : U.toScheme,
      ∃ ρ : Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk (U.ι w),
        (∀ a, algebraMap (X.presheaf.stalk (U.ι w)) X.functionField (ρ.hom a) =
          ιf (algebraMap (Γ.presheaf.stalk (g w)) Γ.functionField a)) ∧
        ∀ hx : U.ι w ∈ U, U.fromSpecStalkOfMem (U.ι w) hx ≫ g = Spec.map ρ ≫ Γ.fromSpecStalk (g w))
    (EX : Div X) (EΓ : Div Γ) (hEΓ : EΓ.IsLocPrincipal) (hloc : LocalGens U g ιf EX EΓ)
    (hdom : ∀ V : Γ.Opens, (V : Set Γ).Nonempty → (U.ι ''ᵁ (g ⁻¹ᵁ V) : Set X).Nonempty) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj (OD EX) ≅ (Scheme.Modules.pullback g).obj (OD EΓ)) := by
  let A : U.toScheme.Modules := (OD EX).restrict U.ι
  let φ := phi U g ιf hcompat EX EΓ hloc hdom
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let θ : (Scheme.Modules.pullback g).obj (OD EΓ) ⟶ A := (adj.homEquiv _ _).symm φ
  haveI hinv : AlgebraicGeometry.SheafOfModules.IsInvertible Γ.sheaf.obj Γ.ringCatSheaf.property
      (OD EΓ) := OD_isInvertible hEΓ
  haveI hinvB := Stacks.Chow.isInvertible_pullback g (OD EΓ)
  haveI hfl := Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible
    ((Scheme.Modules.pullback g).obj (OD EΓ))
  haveI hlt : Stacks.SheafOfModules.Invertible.IsLocallyTrivial (R := U.toScheme.ringCatSheaf)
      ((Scheme.Modules.pullback g).obj (OD EΓ)) :=
    Stacks.SheafOfModules.Invertible.isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one
      ((Scheme.Modules.pullback g).obj (OD EΓ)) (h := ⟨hfl.exists_isFiniteLocallyFreeOfRankData⟩)
  have hθ : IsIso θ := by
    refine isIso_of_local_bijective θ (fun w => ?_)
    obtain ⟨W1, hw1, eB, hB⟩ := exists_local_generator ((Scheme.Modules.pullback g).obj (OD EΓ)) w
    obtain ⟨Vx, Wx, h, hgV, hxW, h0, hWsub, hΓ, hX⟩ := hloc (U.ι w) w.2
    have hgw : g ⟨U.ι w, w.2⟩ = g w := congrArg g (Subtype.ext rfl)
    rw [hgw] at hgV
    have hVx : (Vx : Set Γ).Nonempty := ⟨g w, hgV⟩
    have hWx : (Wx : Set X).Nonempty := ⟨U.ι w, hxW⟩
    refine ⟨W1 ⊓ g ⁻¹ᵁ Vx ⊓ U.ι ⁻¹ᵁ Wx, ⟨⟨hw1, hgV⟩, hxW⟩, fun V' hV' hne => ?_⟩
    have hV1 : V' ≤ W1 := fun y hy => (hV' hy).1.1
    have hV2 : V' ≤ g ⁻¹ᵁ Vx := fun y hy => (hV' hy).1.2
    have hV3 : U.ι ''ᵁ V' ≤ Wx := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hV' hy).2
    have hne' : (U.ι ''ᵁ V' : Set X).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨U.ι y, y, hy, rfl⟩
    have hsec : ODCond EΓ Vx h := (odGen EΓ hVx hΓ).2
    let b : Γ((Scheme.Modules.pullback g).obj (OD EΓ), V') :=
      ConcreteCategory.hom (((Scheme.Modules.pullback g).obj (OD EΓ)).presheaf.map (homOfLE hV2).op)
        (ConcreteCategory.hom ((adj.unit.app (OD EΓ)).app Vx) (odGen EΓ hVx hΓ))
    refine bijective_of_generator (R := Γ(U.toScheme, V'))
      (M := Γ((Scheme.Modules.pullback g).obj (OD EΓ), V')) (N := Γ(A, V'))
      (Scheme.Modules.Hom.app θ V').hom (fun c m => Scheme.Modules.Hom.app_smul θ c m)
      (ConcreteCategory.hom (((Scheme.Modules.pullback g).obj (OD EΓ)).presheaf.map (homOfLE hV1).op) eB)
      (odRes EX hV3 (odGen EX hWx hX)) b ?_ ?_ ?_
    · exact hB V' hV1
    · have hb := odTriv_bijective EX hWx hX (by simpa using h0) hV3
      show Function.Bijective
        (⇑(odTriv EX hWx hX hV3) ∘ ⇑(ConcreteCategory.hom (U.ι.appIso V').inv))
      exact hb.comp (ConcreteCategory.bijective_of_isIso (U.ι.appIso V').inv)
    · have hunit : adj.unit.app (OD EΓ) ≫ (Scheme.Modules.pushforward g).map θ = φ := by
        have := adj.homEquiv_unit (X := OD EΓ) (Y := A) (f := θ)
        rw [← this]
        exact (adj.homEquiv _ _).apply_symm_apply φ
      have h1 := ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f Vx) hunit)
        (odGen EΓ hVx hΓ)
      obtain ⟨S, hS⟩ : ∃ S : Γ((Scheme.Modules.pullback g).obj (OD EΓ), g ⁻¹ᵁ Vx),
          S = ConcreteCategory.hom ((adj.unit.app (OD EΓ)).app Vx) (odGen EΓ hVx hΓ) := ⟨_, rfl⟩
      have h2 : (ConcreteCategory.hom (Scheme.Modules.Hom.app θ (g ⁻¹ᵁ Vx))) S =
          (ConcreteCategory.hom (Scheme.Modules.Hom.app φ Vx)) (odGen EΓ hVx hΓ) := by
        rw [hS]; exact h1
      have hnat : (Scheme.Modules.Hom.app θ V').hom
          (ConcreteCategory.hom (((Scheme.Modules.pullback g).obj (OD EΓ)).presheaf.map
            (homOfLE hV2).op) S) =
          ConcreteCategory.hom (A.presheaf.map (homOfLE hV2).op)
            ((Scheme.Modules.Hom.app θ (g ⁻¹ᵁ Vx)).hom S) :=
        ConcreteCategory.congr_hom (θ.mapPresheaf.naturality (homOfLE hV2).op) S
      have hb : b = ConcreteCategory.hom (((Scheme.Modules.pullback g).obj (OD EΓ)).presheaf.map
            (homOfLE hV2).op) S := by rw [hS]
      rw [hb]
      refine hnat.trans ?_
      rw [h2]
      apply Subtype.ext
      have hsub : U.ι ''ᵁ V' ≤ U.ι ''ᵁ (g ⁻¹ᵁ Vx) := U.ι.opensFunctor.monotone hV2
      refine Eq.trans (rfl : _ = (odRes EX hsub ((φ.val.app (Opposite.op Vx)) (odGen EΓ hVx hΓ) :
        odGroup EX (U.ι ''ᵁ (g ⁻¹ᵁ Vx)))).1) ?_
      rw [odRes_val_of_nonempty _ _ hne']
      exact (odRes_val_of_nonempty EX hsub hne' _).trans
        (phi_app U g ιf hcompat EX EΓ hloc hdom Vx (odGen EΓ hVx hΓ))
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app (OD EX)).symm ≪≫ (asIso θ).symm⟩

end KLOS.Pencil.ParamCurve

end
