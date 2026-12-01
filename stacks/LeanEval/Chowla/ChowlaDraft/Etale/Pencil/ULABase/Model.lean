module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase.Local

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# ULA basic layer II: coordinate model, finite base change and étale/open comparison

The coordinate torus, finite pullback lifts, ULA invariance under isomorphism, composition with étale
maps and open immersions, and finite-fibre strict henselizations.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section CoordinateModel

/-- The unit `x₁ ⋯ x_r` of the coordinate-complement `𝔾_m^r_R ⊂ 𝔸^r_R`. -/
abbrev coordProd (R : Type u) [CommRing R] (r : ℕ) : MvPolynomial (Fin r) R :=
  ∏ i : Fin r, MvPolynomial.X i

/-- The partial product `∏_{i ∈ I} x_i` of the coordinates in `I`. -/
abbrev coordProdOn (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) : MvPolynomial (Fin r) R :=
  ∏ i ∈ I, MvPolynomial.X i

lemma coordProdOn_univ (R : Type u) [CommRing R] (r : ℕ) :
    coordProdOn R r Finset.univ = coordProd R r := rfl

/-- The coordinate-complement `𝔾_m^r_R` as the localization of `R[x₁, …, x_r]` at `x₁ ⋯ x_r`. -/
abbrev coordTorus (R : Type u) [CommRing R] (r : ℕ) := Localization.Away (coordProd R r)

lemma isUnit_coordProd (R : Type u) [CommRing R] (r : ℕ) :
    IsUnit (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- The canonical map `(X ×_S S') ⟶ (Y ×_S S')` induced by `f : X ⟶ Y`. -/
noncomputable def finitePullbackLift {X Y S S' : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (g' : S' ⟶ S) :
    pullback (f ≫ g) g' ⟶ pullback g g' :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by simp [pullback.condition])

instance {X Y S S' : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ S) (g' : S' ⟶ S) :
    IsFinite (finitePullbackLift f g g') := by
  have hR : IsPullback (pullback.snd g g') (pullback.fst g g') g' g :=
    (IsPullback.of_hasPullback g g').flip
  have hO : IsPullback (finitePullbackLift f g g' ≫ pullback.snd g g') (pullback.fst (f ≫ g) g')
      g' (f ≫ g) := by
    have : finitePullbackLift f g g' ≫ pullback.snd g g' = pullback.snd (f ≫ g) g' := by
      simp only [finitePullbackLift, pullback.lift_snd]
    rw [this]; exact (IsPullback.of_hasPullback (f ≫ g) g').flip
  have hL : IsPullback (finitePullbackLift f g g') (pullback.fst (f ≫ g) g') (pullback.fst g g') f :=
    IsPullback.of_right hO (by simp only [finitePullbackLift]; exact pullback.lift_fst _ _ _) hR
  exact MorphismProperty.of_isPullback hL.flip ‹IsFinite f›

lemma pullbackLift_comp {X Y S S' : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (g' : S' ⟶ S) :
    finitePullbackLift f g g' ≫ pullback.snd g g' = pullback.snd (f ≫ g) g' := by
  simp only [finitePullbackLift, pullback.lift_snd]

/-- For a finite (integral) morphism, direct image is exact, so its unbounded derived functor is
the degreewise functor on derived categories. -/
noncomputable def smallEtaleDerivedPushforwardAbIsoMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    smallEtaleDerivedPushforwardAb f ≅ (smallEtalePushforwardAb f).mapDerivedCategory :=
  Functor.rightDerivedUnique (smallEtaleDerivedPushforwardAb f)
    (smallEtalePushforwardAb f).mapDerivedCategory
    (smallEtaleDerivedPushforwardAbUnit f)
    (smallEtalePushforwardAb f).mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso _ (.up ℤ))

/-- **Finite base change for pushforward**: the pullback of `f_* K` to `Y ×_S S'` is
`f'_* (K|_{X ×_S S'})` (Stacks `isIso_smallEtaleBaseChangeAb_of_isFinite`; the square
`X ×_S S' → Y ×_S S'` over `X → Y` is cartesian). -/
noncomputable def pullbackPushforwardIso {X Y S S' : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ S)
    (g' : S' ⟶ S) (K : smallEtaleDerivedCategory X) :
    (smallEtaleDerivedPullbackAb (pullback.fst g g')).obj ((smallEtaleDerivedPushforwardAb f).obj K) ≅
      (smallEtaleDerivedPushforwardAb (finitePullbackLift f g g')).obj
        ((smallEtaleDerivedPullbackAb (pullback.fst (f ≫ g) g')).obj K) := by
  have hO : IsPullback (finitePullbackLift f g g') (pullback.fst (f ≫ g) g') (pullback.fst g g') f := by
    have hR : IsPullback (pullback.snd g g') (pullback.fst g g') g' g :=
      (IsPullback.of_hasPullback g g').flip
    have hO : IsPullback (finitePullbackLift f g g' ≫ pullback.snd g g')
        (pullback.fst (f ≫ g) g') g' (f ≫ g) := by
      rw [pullbackLift_comp]; exact (IsPullback.of_hasPullback (f ≫ g) g').flip
    exact IsPullback.of_right hO (by simp only [finitePullbackLift]; exact pullback.lift_fst _ _ _) hR
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite (pullback.fst g g') f
    (finitePullbackLift f g g') (pullback.fst (f ≫ g) g') hO
  let e1 : smallEtalePushforwardAb f ⋙ smallEtalePullbackAb (pullback.fst g g') ≅
      smallEtalePullbackAb (pullback.fst (f ≫ g) g') ⋙
        smallEtalePushforwardAb (finitePullbackLift f g g') :=
    asIso (smallEtaleBaseChangeAb (pullback.fst g g') f (finitePullbackLift f g g')
      (pullback.fst (f ≫ g) g') hO.w)
  have e2 := Stacks.CategoryHomology.mapDerivedCategoryCompIsoOfNatIso _ _ _ _ e1
  exact (smallEtaleDerivedPullbackAb (pullback.fst g g')).mapIso
      ((smallEtaleDerivedPushforwardAbIsoMap f).app K) ≪≫ e2.app K ≪≫
    ((smallEtaleDerivedPushforwardAbIsoMap (finitePullbackLift f g g')).app _).symm

/-- Local acyclicity relative to `K` does not depend on the big étale site (Stacks
`StrictHenselizationDependence`, `strictHenselizationSquareMap_siteChange`). -/
theorem isLocallyAcyclicRelative_iff_of_sites {X S : Scheme.{u}} (B B' : BigEtaleSite.{u})
    (hX : B.Contains X) (hS : B.Contains S) (hX' : B'.Contains X) (hS' : B'.Contains S)
    (f : X ⟶ S) (K : smallEtaleDerivedCategory X) :
    IsLocallyAcyclicRelative B hX hS f K ↔ IsLocallyAcyclicRelative B' hX' hS' f K :=
  forall_congr' fun x => isLocallyAcyclicAt_siteIndependent f K x B B' hX hS hX' hS'

/-- Local acyclicity relative to `K` only depends on `K` up to isomorphism (naturality of
`vanishingCyclesFibreMap`). -/
theorem isLocallyAcyclicRelative_congr_iso {X S : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) {K K' : smallEtaleDerivedCategory X}
    (e : K ≅ K') : IsLocallyAcyclicRelative B hX hS f K ↔ IsLocallyAcyclicRelative B hX hS f K' := by
  have key : ∀ {K K' : smallEtaleDerivedCategory X}, (K ≅ K') →
      IsLocallyAcyclicRelative B hX hS f K → IsLocallyAcyclicRelative B hX hS f K' := by
    intro K K' e hK x t
    haveI := hK x t
    exact (NatTrans.isIso_app_iff_of_iso _ e).1 (hK x t)
  exact ⟨key e, key e.symm⟩

/-- ULA relative to `K` only depends on `K` up to isomorphism. -/
theorem isUniversallyLocallyAcyclicRelative_congr_iso {X S : Scheme.{u}} (f : X ⟶ S)
    {K K' : smallEtaleDerivedCategory X} (e : K ≅ K') :
    IsUniversallyLocallyAcyclicRelative f K ↔ IsUniversallyLocallyAcyclicRelative f K' := by
  constructor
  · intro h S' g B hX hS
    exact (isLocallyAcyclicRelative_congr_iso B hX hS _
      ((smallEtaleDerivedPullbackAb (pullback.fst f g)).mapIso e)).1 (h S' g B hX hS)
  · intro h S' g B hX hS
    exact (isLocallyAcyclicRelative_congr_iso B hX hS _
      ((smallEtaleDerivedPullbackAb (pullback.fst f g)).mapIso e)).2 (h S' g B hX hS)

/-- **ULA is étale-local on the source** (converse of `isLocallyAcyclicAt_of_etale`): if `f : X ⟶ S` is ULA
relative to `K` and `ψ : W ⟶ X` is étale, then `ψ ≫ f` is ULA relative to `ψ⁻¹ K`.
Proof: `W ×_S S' → X ×_S S'` is étale (base change); the strict henselizations at `w` and at its image agree
(`isIso_strictHenselizationSquareMap_of_etale`), hence so do the vanishing-cycle varieties, and the map
`α` at `w` is identified with `α` at the image point. -/
theorem isUniversallyLocallyAcyclicRelative_comp_etale {W X S : Scheme.{u}} (ψ : W ⟶ X) [Etale ψ]
    (f : X ⟶ S) (K : smallEtaleDerivedCategory X) (h : IsUniversallyLocallyAcyclicRelative f K) :
    IsUniversallyLocallyAcyclicRelative (ψ ≫ f) ((smallEtaleDerivedPullbackAb ψ).obj K) := by
  intro S' g B hW' hS' w'
  let φ' : pullback (ψ ≫ f) g ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ ψ) (pullback.snd _ _) (by simp [pullback.condition])
  have hφ'fst : φ' ≫ pullback.fst f g = pullback.fst _ _ ≫ ψ := pullback.lift_fst _ _ _
  have hφ'snd : φ' ≫ pullback.snd f g = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback (pullback.fst (ψ ≫ f) g) φ' ψ (pullback.fst f g) :=
    IsPullback.of_bot (by rw [hφ'snd]; exact IsPullback.of_hasPullback (ψ ≫ f) g)
      hφ'fst.symm (IsPullback.of_hasPullback f g)
  haveI : Etale φ' := MorphismProperty.of_isPullback hpb inferInstance
  have : Small.{u} ({pullback f g, S', pullback (ψ ≫ f) g} : Set Scheme.{u}) := inferInstance
  let B' := BigEtaleSite.ofSet ({pullback f g, S', pullback (ψ ≫ f) g} : Set Scheme.{u})
  have hX'' : B'.Contains (pullback f g) := BigEtaleSite.contains_ofSet _ (by simp)
  have hS'' : B'.Contains S' := BigEtaleSite.contains_ofSet _ (by simp)
  have hW'' : B'.Contains (pullback (ψ ≫ f) g) := BigEtaleSite.contains_ofSet _ (by simp)
  rw [isLocallyAcyclicAt_siteIndependent _ _ w' B B' hW' hS' hW'' hS'']
  have hX := h S' g B' hX'' hS'' (w'.map φ')
  refine isLocallyAcyclicAt_comp_etale' B' hW'' hX'' hS'' φ' (pullback.snd f g)
    (pullback.snd (ψ ≫ f) g) hφ'snd _ _ ?_ w' hX
  exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso φ' (pullback.fst f g))).app K ≪≫
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) hφ'fst) ≪≫
    ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso (pullback.fst (ψ ≫ f) g) ψ)).app K).symm)

section OpenBase
open AlgebraicGeometry.Scheme
variable {X : Scheme.{u}} (B : BigEtaleSite.{u}) (hX : B.Contains X) (x : GeometricPoint X)
  {T T' : Scheme.{u}} (q : T ⟶ strictHenselization B X hX x) (q' : T' ⟶ strictHenselization B X hX x)
  (e : T' ⟶ T) [IsIso e]

/-- The canonical map `K_x ⟶ RΓ(T, K)` of Tag 0GJN is invertible for `q` iff for `e ≫ q`, `e` an
isomorphism. -/
theorem isIso_vanishingCyclesMap_app_comp_iff (hq : q' = e ≫ q) (K : smallEtaleDerivedCategory X) :
    IsIso ((vanishingCyclesMap B X hX x q').app K) ↔
      IsIso ((vanishingCyclesMap B X hX x q).app K) := by
  subst hq
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor (strictHenselization B X hX x)
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T'
  rw [isIso_vanishingCyclesMap_app_iff, isIso_vanishingCyclesMap_app_iff]
  haveI : IsIso (smallEtaleDerivedGlobalSectionsRestriction e) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction e
  rw [smallEtaleDerivedGlobalSectionsRestriction_comp e q]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp]
  rw [isIso_comp_right_iff]

end OpenBase

/-- **Local acyclicity at a point is unchanged by composing with an étale morphism on the base**:
if `f' : X' ⟶ T₀` is locally acyclic at `x` relative to `K` and `ρ' : T₀ ⟶ T` is étale, then so is
`f' ≫ ρ'` (the strict henselizations of `T₀` and `T` agree, so the varieties of vanishing cycles do). -/
theorem isLocallyAcyclicAt_comp_etale_base {X' T₀ T : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hT₀ : B.Contains T₀) (hT : B.Contains T) (f' : X' ⟶ T₀) (ρ' : T₀ ⟶ T)
    [Etale ρ'] (K : smallEtaleDerivedCategory X') (x : GeometricPoint X')
    (h : IsLocallyAcyclicAt B hX hT₀ f' K x) : IsLocallyAcyclicAt B hX hT (f' ≫ ρ') K x := by
  intro t
  have e := geometricPoint_map_comp x f' ρ'
  haveI := isIso_strictHenselizationSquareMap_of_etale B hT₀ hT ρ' (x.map f')
  set ψ' := strictHenselizationSquareMap B hT₀ hT ρ' (x.map f') ≫
    eqToHom (congrArg (strictHenselization B T hT) e.symm) with hψ'
  haveI : IsIso ψ' := by rw [hψ']; infer_instance
  have hsq := strictHenselizationSquareMap_comp_eqToHom B hX hT₀ hT f' ρ' x
  have hsq' : strictHenselizationSquareMap B hX hT (f' ≫ ρ') x =
      strictHenselizationSquareMap B hX hT₀ f' x ≫ ψ' := by
    rw [hψ', ← Category.assoc, ← hsq]; simp
  let t₀ : GeometricPoint (strictHenselization B T₀ hT₀ (x.map f')) :=
    ⟨t.residueField, t.hom ≫ inv ψ'⟩
  let ι : vanishingCyclesFibre B hX hT₀ f' x t₀ ⟶ vanishingCyclesFibre B hX hT (f' ≫ ρ') x t :=
    pullback.map _ _ _ _ (𝟙 _) (𝟙 _) ψ' (by simp [t₀]) (by simpa using hsq'.symm)
  haveI : IsIso ι := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hι : vanishingCyclesFibreToStrictHenselization B hX hT₀ f' x t₀ =
      ι ≫ vanishingCyclesFibreToStrictHenselization B hX hT (f' ≫ ρ') x t := by
    simp only [ι, vanishingCyclesFibreToStrictHenselization, pullback.map, Category.comp_id]
    exact (pullback.lift_snd _ _ _).symm
  exact (isIso_vanishingCyclesMap_app_comp_iff B hX x _ _ ι hι K).1 (h t₀)

/-- **ULA is stable under composition with an open immersion on the base**: if `f : X ⟶ S` is ULA relative
to `K` and `ρ : S ⟶ S'` is an open immersion, then `f ≫ ρ` is ULA relative to `K` (base change along
`g : T ⟶ S'` factors through the open `T ×_{S'} S ⊂ T`, which does not change strict henselizations of `T`). -/
theorem isUniversallyLocallyAcyclicRelative_comp_isOpenImmersion {X S S' : Scheme.{u}} (f : X ⟶ S)
    (ρ : S ⟶ S') [IsOpenImmersion ρ] (K : smallEtaleDerivedCategory X)
    (h : IsUniversallyLocallyAcyclicRelative f K) :
    IsUniversallyLocallyAcyclicRelative (f ≫ ρ) K := by
  intro T g B hP hT x
  -- `T₀ = T ×_{S'} S`, an open subscheme of `T`; `P₀ = X ×_S T₀ ≅ X ×_{S'} T`
  let a : pullback ρ g ⟶ S := pullback.fst ρ g
  let b : pullback ρ g ⟶ T := pullback.snd ρ g
  have hpb : IsPullback (pullback.fst f a) (pullback.snd f a ≫ b) (f ≫ ρ) g :=
    IsPullback.paste_vert (IsPullback.of_hasPullback f a)
      (IsPullback.of_hasPullback ρ g)
  let θ : pullback f a ≅ pullback (f ≫ ρ) g := hpb.isoPullback
  have hθfst : θ.hom ≫ pullback.fst (f ≫ ρ) g = pullback.fst f a := hpb.isoPullback_hom_fst
  have hθsnd : θ.hom ≫ pullback.snd (f ≫ ρ) g = pullback.snd f a ≫ b := hpb.isoPullback_hom_snd
  have : Small.{u} ({pullback (f ≫ ρ) g, T, pullback f a, pullback ρ g} : Set Scheme.{u}) :=
    inferInstance
  let B' := BigEtaleSite.ofSet ({pullback (f ≫ ρ) g, T, pullback f a, pullback ρ g} : Set Scheme.{u})
  have hP' : B'.Contains (pullback (f ≫ ρ) g) := BigEtaleSite.contains_ofSet _ (by simp)
  have hT' : B'.Contains T := BigEtaleSite.contains_ofSet _ (by simp)
  have hP0 : B'.Contains (pullback f a) := BigEtaleSite.contains_ofSet _ (by simp)
  have hT0 : B'.Contains (pullback ρ g) := BigEtaleSite.contains_ofSet _ (by simp)
  rw [isLocallyAcyclicAt_siteIndependent _ _ x B B' hP hT hP' hT']
  let x₀ : GeometricPoint (pullback f a) := x.map (inv θ.hom)
  have hx₀ : x₀.map θ.hom = x := by
    cases x
    simp [x₀, GeometricPoint.map]
  rw [← hx₀]
  have h0 := h (pullback ρ g) a B' hP0 hT0 x₀
  have h1 := isLocallyAcyclicAt_comp_etale_base B' hP0 hT0 hT' (pullback.snd f a) b _ x₀ h0
  refine isLocallyAcyclicAt_of_etale B' hP0 hP' hT' θ.hom (pullback.snd (f ≫ ρ) g)
    (pullback.snd f a ≫ b) hθsnd _ _ ?_ x₀ h1
  exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso θ.hom (pullback.fst (f ≫ ρ) g))).app K ≪≫
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) hθfst))

/-- **Finite over strictly henselian is a finite disjoint union of strict henselizations**
(Stacks 04GG): for `f : X' ⟶ Y'` finite and `y` a geometric point of `Y'`, there are finitely many
geometric points `x_j` of `X'` over `y` such that `X' ×_{Y'} Spec 𝒪^{sh}_{Y',y}` is the coproduct of the
`Spec 𝒪^{sh}_{X',x_j}` (via the canonical maps). -/
theorem exists_finiteFibreStrictHenselization_isColimit {X' Y' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (f : X' ⟶ Y') [IsFinite f] (y : GeometricPoint Y') :
    ∃ (J : Type u) (_ : Finite J) (x : J → GeometricPoint X') (hx : ∀ j, (x j).map f = y),
      Nonempty (IsColimit (Cofan.mk (pullback f (strictHenselizationToBase B Y' hY y))
        fun j => finiteFibreStrictHenselizationPiece B hX hY f y (x j) (hx j))) := by
  classical
  obtain ⟨K, yh⟩ := y
  have hdec := finite_baseChange_strictHenselization_decomposition f B hY
    (⟨K, yh⟩ : GeometricPoint Y')
  dsimp only at hdec
  obtain ⟨hfin, A, hA, e, p, hp⟩ := hdec
  haveI := hfin
  haveI : ∀ i, StrictlyHenselianLocalRing (A i) := hA
  let L := {g : Spec (.of K) ⟶ X' // g ≫ f = yh}
  let xs : L → GeometricPoint X' := fun i => ⟨K, i.val⟩
  have hxs : ∀ i : L, (xs i).map f = (⟨K, yh⟩ : GeometricPoint Y') := fun i =>
    congrArg (fun h => (⟨K, h⟩ : GeometricPoint Y')) i.2
  refine ⟨L, hfin, xs, hxs, ?_⟩
  let ι : ∀ i : L, Spec (A i) ⟶ pullback f (strictHenselizationToBase B Y' hY
      (⟨K, yh⟩ : GeometricPoint Y')) := fun i => Sigma.ι (fun j : L => Spec (A j)) i ≫ e.hom
  have hN : ∀ i : L, ∃ N : strictHenselization B X' hX (xs i) ⟶ Spec (A i), IsIso N ∧
      N ≫ ι i = finiteFibreStrictHenselizationPiece B hX hY f ⟨K, yh⟩ (xs i) (hxs i) := fun i =>
    exists_isIso_comp_eq_piece_of_lifts B hX hY f K i.val yh i.2 (hxs i) (ι i) (p i)
      (hp i).1 (hp i).2
  choose N hNiso hNeq using hN
  haveI : ∀ i, IsIso (N i) := hNiso
  have hc0 : IsColimit (Cofan.mk (pullback f (strictHenselizationToBase B Y' hY
      (⟨K, yh⟩ : GeometricPoint Y'))) ι) :=
    IsColimit.ofIsoColimit (coproductIsCoproduct (fun j : L => Spec (A j)))
      (Cofan.ext e fun i => rfl)
  refine ⟨mkCofanColimit _ (fun t => hc0.desc (Cofan.mk t.pt fun i => inv (N i) ≫ t.inj i))
    (fun t i => ?_) (fun t m hm => ?_)⟩
  · change finiteFibreStrictHenselizationPiece B hX hY f ⟨K, yh⟩ (xs i) (hxs i) ≫ _ = _
    have h := hc0.fac (Cofan.mk t.pt fun i => inv (N i) ≫ t.inj i) ⟨i⟩
    change ι i ≫ _ = inv (N i) ≫ t.inj i at h
    rw [← hNeq i, Category.assoc, h]
    simp
  · refine hc0.uniq (Cofan.mk t.pt fun i => inv (N i) ≫ t.inj i) m fun j => ?_
    obtain ⟨i⟩ := j
    simp only [Cofan.mk_pt, Cofan.mk_ι_app]
    rw [← cancel_epi (N i), IsIso.hom_inv_id_assoc, ← hm i]
    simp [← hNeq i]

end CoordinateModel

end ChowlaDraft.Pencil
