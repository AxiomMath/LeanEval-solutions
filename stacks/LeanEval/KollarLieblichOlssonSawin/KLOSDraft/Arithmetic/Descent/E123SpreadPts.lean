module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Schemes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadPtsAux
public import StacksFrontier.AlgebraicGeometry.Limits.AffineSiteRelativeNoetherianApproximation

set_option maxSynthPendingDepth 3

/-!
# Spreading out a group homomorphism of points over a field to a finitely generated subalgebra
(functor-of-points form of EGA IV 8.8.2 + 8.5.2 for `K' = colim Λ[i]`; see
`blueprint/B-descent-E123glue.md`)

`Λ → K'` a ring map to a field, `X, Y` finitely presented group schemes over `Spec Λ`.  A natural
family of group homomorphisms `X(θ∘Λ) → Y(θ∘Λ)` for `θ : K' → T` is the restriction of such a family
for `ω : Λ[i] → T`, for some finite `i ⊆ K'`, where `Λ[i] = Algebra.adjoin Λ i ⊆ K'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory KLOS.Neron.Spec
open scoped CategoryTheory.MonObj
open KLOS.Descent

universe u

namespace KLOS.Descent.E123

/-- Stage one of `exists_spread_pts_hom`: the generic datum over `A₀` is a morphism of base
changes over `K'`. -/
theorem exists_spread_stage_one {Λ K' A₀ : Type u} [CommRing Λ] [Field K'] [Algebra Λ K']
    [CommRing A₀] (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (F : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt X (θ.comp (algebraMap Λ K')) →* PtsAt Y (θ.comp (algebraMap Λ K')))
    (hF : ∀ {T T' : Type u} [CommRing T] [CommRing T'] (θ : K' →+* T) (ρ : T →+* T')
      (θ' : K' →+* T') (h : ρ.comp θ = θ') (x : PtsAt X (θ.comp (algebraMap Λ K'))),
      F θ' (PtsAt.map X ρ (ringHom_comp_comp_eq _ h) x) =
        PtsAt.map Y ρ (ringHom_comp_comp_eq _ h) (F θ x))
    (a0 : Λ →+* A₀) (κ0 : A₀ →+* K')
    (hθ0 : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      (θ.comp κ0).comp a0 = θ.comp (algebraMap Λ K')) :
    ∃ f : BbcG κ0 (BbcG a0 X) ⟶ BbcG κ0 (BbcG a0 Y),
      ∀ {T : Type u} [CommRing T] (θ : K' →+* T) (y : PtsAt (BbcG a0 X) (θ.comp κ0)),
        evalOmega κ0 κ0 (BbcG a0 X) (BbcG a0 Y) f θ rfl rfl y =
          pullLift a0 Y (θ.comp κ0) (hθ0 θ)
            (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) y)) := by
  let G : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt (BbcG a0 X) (θ.comp κ0) → PtsAt (BbcG a0 Y) (θ.comp κ0) :=
    fun {T} _ θ y => pullLift a0 Y (θ.comp κ0) (hθ0 θ)
      (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) y))
  have hGnat : ∀ {T T' : Type u} [CommRing T] [CommRing T'] (θ : K' →+* T) (ρ : T →+* T')
      (θ' : K' →+* T') (h : ρ.comp θ = θ') (y : PtsAt (BbcG a0 X) (θ.comp κ0)),
      G θ' (PtsAt.map (BbcG a0 X) ρ (ringHom_comp_comp_eq _ h) y) =
        PtsAt.map (BbcG a0 Y) ρ (ringHom_comp_comp_eq _ h) (G θ y) := by
    intro T T' _ _ θ ρ θ' h y
    have hρ : ρ.comp (θ.comp (algebraMap Λ K')) = θ'.comp (algebraMap Λ K') := by
      rw [← RingHom.comp_assoc, h]
    have hω : ρ.comp (θ.comp κ0) = θ'.comp κ0 := by rw [← RingHom.comp_assoc, h]
    show pullLift a0 Y (θ'.comp κ0) (hθ0 θ')
        (F θ' (pullProj a0 X (θ'.comp κ0) (hθ0 θ') (PtsAt.map (BbcG a0 X) ρ hω y))) =
      PtsAt.map (BbcG a0 Y) ρ hω (pullLift a0 Y (θ.comp κ0) (hθ0 θ)
        (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) y)))
    rw [pullProj_map a0 X (θ.comp κ0) (hθ0 θ) ρ (θ'.comp κ0) hω _ (hθ0 θ') hρ y,
      hF θ ρ θ' h _,
      pullLift_map a0 Y (θ.comp κ0) (hθ0 θ) ρ (θ'.comp κ0) hω _ (hθ0 θ') hρ]
  obtain ⟨f, hf⟩ := exists_hom_of_pts_natTrans (X := BbcG κ0 (BbcG a0 X)) (Y := BbcG κ0 (BbcG a0 Y))
    (fun R _ θ z => pullLift κ0 (BbcG a0 Y) θ rfl (G θ (pullProj κ0 (BbcG a0 X) θ rfl z)))
    (by
      intro R R' _ _ θ θ' φ h z
      have hφ : φ.comp (θ.comp κ0) = θ'.comp κ0 := by rw [← RingHom.comp_assoc, h]
      show pullLift κ0 (BbcG a0 Y) θ' rfl (G θ' (pullProj κ0 (BbcG a0 X) θ' rfl
        (PtsAt.map (BbcG κ0 (BbcG a0 X)) φ h z))) = _
      rw [pullProj_map κ0 (BbcG a0 X) θ rfl φ θ' h _ rfl hφ z, hGnat θ φ θ' h,
        pullLift_map κ0 (BbcG a0 Y) θ rfl φ θ' h _ rfl hφ])
  refine ⟨f, fun {T} _ θ y => ?_⟩
  unfold evalOmega
  rw [hf]
  simp only [pullProj_pullLift]
  rfl

/-- Two homomorphisms of group schemes `(g ∘ fst) * (g ∘ snd)` and `(fst * snd) ∘ g`, which agree on
all `K'`-points, agree after base change to `K'`. -/
theorem baseChange_mul_eq_of_pts_mul {A₀ Aj K' : Type u} [CommRing A₀] [CommRing Aj] [CommRing K']
    (ρ : A₀ →+* Aj) (κj : Aj →+* K') (U V : Over (Spec (CommRingCat.of A₀))) [GrpObj U] [GrpObj V]
    (g' : BbcG ρ U ⟶ BbcG ρ V)
    (hKmul : ∀ {T : Type u} [CommRing T] (θ : K' →+* T)
      (z₁ z₂ : PtsAt (BbcG ρ U) (θ.comp κj)), (z₁ * z₂) ≫ g' = (z₁ ≫ g') * (z₂ ≫ g')) :
    (Over.pullback (Spec.map (CommRingCat.ofHom κj))).map
        ((fst (BbcG ρ U) (BbcG ρ U) ≫ g') * (snd (BbcG ρ U) (BbcG ρ U) ≫ g')) =
      (Over.pullback (Spec.map (CommRingCat.ofHom κj))).map
        ((fst (BbcG ρ U) (BbcG ρ U) * snd (BbcG ρ U) (BbcG ρ U)) ≫ g') := by
  apply hom_ext_pts
  intro R _ θ z
  have hz := (pullLift_pullProj κj (BbcG ρ U ⊗ BbcG ρ U) θ rfl z).symm
  rw [hz, ← pullLift_comp, ← pullLift_comp]
  congr 1
  set z₀ := pullProj κj (BbcG ρ U ⊗ BbcG ρ U) θ rfl z
  show z₀ ≫ ((fst _ _ ≫ g') * (snd _ _ ≫ g')) = z₀ ≫ ((fst _ _ * snd _ _) ≫ g')
  have e1 : z₀ ≫ ((fst _ _ ≫ g') * (snd _ _ ≫ g')) =
      (z₀ ≫ fst _ _ ≫ g') * (z₀ ≫ snd _ _ ≫ g') := MonObj.comp_mul _ _ _
  have e2 : z₀ ≫ ((fst _ _ * snd _ _) ≫ g') = ((z₀ ≫ fst _ _) * (z₀ ≫ snd _ _)) ≫ g' := by
    rw [← Category.assoc, MonObj.comp_mul]
  rw [e1, e2, hKmul θ, Category.assoc, Category.assoc]

/-- The point homomorphism `X(ω ∘ ψ) → Y(ω ∘ ψ)` induced by `g'` at a stage. -/
def spreadTau {Λ A₀ Aj Aj' : Type u} [CommRing Λ] [CommRing A₀] [CommRing Aj] [CommRing Aj']
    (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (a0 : Λ →+* A₀) (ρ : A₀ →+* Aj) (ρ'' : Aj →+* Aj') (ψ : Λ →+* Aj')
    (hω : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T), ((ω.comp ρ'').comp ρ).comp a0 = ω.comp ψ)
    (g' : BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y)) {T : Type u} [CommRing T] (ω : Aj' →+* T)
    (x : PtsAt X (ω.comp ψ)) : PtsAt Y (ω.comp ψ) :=
  pullProj a0 Y ((ω.comp ρ'').comp ρ) (hω ω)
    (evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g' (ω.comp ρ'') rfl rfl
      (pullLift a0 X ((ω.comp ρ'').comp ρ) (hω ω) x))

theorem spreadTau_mul {Λ A₀ Aj Aj' : Type u} [CommRing Λ] [CommRing A₀] [CommRing Aj]
    [CommRing Aj'] (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (a0 : Λ →+* A₀) (ρ : A₀ →+* Aj) (ρ'' : Aj →+* Aj') (ψ : Λ →+* Aj')
    (hω : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T), ((ω.comp ρ'').comp ρ).comp a0 = ω.comp ψ)
    (g' : BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y))
    (hmul'' : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T)
      (z₁ z₂ : PtsAt (BbcG ρ (BbcG a0 X)) (ω.comp ρ'')),
      (z₁ * z₂) ≫ g' = (z₁ ≫ g') * (z₂ ≫ g'))
    {T : Type u} [CommRing T] (ω : Aj' →+* T) (x x' : PtsAt X (ω.comp ψ)) :
    spreadTau X Y a0 ρ ρ'' ψ hω g' ω (x * x') =
      spreadTau X Y a0 ρ ρ'' ψ hω g' ω x * spreadTau X Y a0 ρ ρ'' ψ hω g' ω x' := by
  simp only [spreadTau, evalOmega, pullLift_mul]
  rw [hmul'' ω, pullProj_mul, pullProj_mul]

theorem spreadTau_nat {Λ A₀ Aj Aj' : Type u} [CommRing Λ] [CommRing A₀] [CommRing Aj]
    [CommRing Aj'] (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (a0 : Λ →+* A₀) (ρ : A₀ →+* Aj) (ρ'' : Aj →+* Aj') (ψ : Λ →+* Aj')
    (hω : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T), ((ω.comp ρ'').comp ρ).comp a0 = ω.comp ψ)
    (g' : BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y))
    {T T' : Type u} [CommRing T] [CommRing T'] (ω : Aj' →+* T) (φ : T →+* T')
    (ω' : Aj' →+* T') (h : φ.comp ω = ω') (x : PtsAt X (ω.comp ψ)) :
    spreadTau X Y a0 ρ ρ'' ψ hω g' ω' (PtsAt.map X φ (ringHom_comp_comp_eq _ h) x) =
      PtsAt.map Y φ (ringHom_comp_comp_eq _ h) (spreadTau X Y a0 ρ ρ'' ψ hω g' ω x) := by
  have h1' : φ.comp ((ω.comp ρ'').comp ρ) = (ω'.comp ρ'').comp ρ := by
    rw [← h]; rfl
  have h2' : φ.comp (ω.comp ρ'') = ω'.comp ρ'' := by
    rw [← h]; rfl
  have h3' : φ.comp (ω.comp ψ) = ω'.comp ψ := by
    rw [← h, RingHom.comp_assoc]
  simp only [spreadTau]
  rw [pullLift_map a0 X ((ω.comp ρ'').comp ρ) (hω ω) φ ((ω'.comp ρ'').comp ρ) h1' _ (hω ω') h3' x,
    evalOmega_nat ρ ρ (BbcG a0 X) (BbcG a0 Y) g' (ω.comp ρ'') rfl rfl φ (ω'.comp ρ'') h2' rfl rfl
      h1' h1',
    pullProj_map a0 Y ((ω.comp ρ'').comp ρ) (hω ω) φ ((ω'.comp ρ'').comp ρ) h1' _ (hω ω') h3']

theorem spreadTau_restrict {Λ K' A₀ Aj : Type u} [CommRing Λ] [Field K'] [Algebra Λ K']
    [CommRing A₀] [CommRing Aj] (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (F : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt X (θ.comp (algebraMap Λ K')) →* PtsAt Y (θ.comp (algebraMap Λ K')))
    (a0 : Λ →+* A₀) (κ0 : A₀ →+* K')
    (hθ0 : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      (θ.comp κ0).comp a0 = θ.comp (algebraMap Λ K'))
    (ρ : A₀ →+* Aj) (κj : Aj →+* K') (hκ : κj.comp ρ = κ0)
    (h1 : ∀ {T : Type u} [CommRing T] (θ : K' →+* T), (θ.comp κj).comp ρ = θ.comp κ0)
    (j' : Finset K') (ρ'' : Aj →+* Algebra.adjoin Λ (j' : Set K'))
    (hρ'' : (Algebra.adjoin Λ (j' : Set K')).val.toRingHom.comp ρ'' = κj)
    (hω : ∀ {T : Type u} [CommRing T] (ω : Algebra.adjoin Λ (j' : Set K') →+* T),
      ((ω.comp ρ'').comp ρ).comp a0 = ω.comp (algebraMap Λ (Algebra.adjoin Λ (j' : Set K'))))
    (g' : BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y))
    (hmain' : ∀ {T : Type u} [CommRing T] (θ : K' →+* T) (y : PtsAt (BbcG a0 X) (θ.comp κ0)),
      evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g' (θ.comp κj) (h1 θ) (h1 θ) y =
        pullLift a0 Y (θ.comp κ0) (hθ0 θ) (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) y)))
    {T : Type u} [CommRing T] (θ : K' →+* T)
    (x : PtsAt X ((θ.comp (Algebra.adjoin Λ (j' : Set K')).val.toRingHom).comp
      (algebraMap Λ (Algebra.adjoin Λ (j' : Set K'))))) :
    spreadTau X Y a0 ρ ρ'' (algebraMap Λ (Algebra.adjoin Λ (j' : Set K'))) hω g'
      (θ.comp (Algebra.adjoin Λ (j' : Set K')).val.toRingHom) x = F θ x := by
  subst hρ''
  subst hκ
  let κj' := (Algebra.adjoin Λ (j' : Set K')).val.toRingHom
  let G : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt (BbcG a0 X) (θ.comp ((κj'.comp ρ'').comp ρ)) → PtsAt (BbcG a0 Y) (θ.comp ((κj'.comp ρ'').comp ρ)) :=
    fun {T} _ θ y => pullLift a0 Y (θ.comp ((κj'.comp ρ'').comp ρ)) (hθ0 θ)
      (F θ (pullProj a0 X (θ.comp ((κj'.comp ρ'').comp ρ)) (hθ0 θ) y))
  unfold spreadTau
  have key : evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g' ((θ.comp κj').comp ρ'') rfl rfl
      (pullLift a0 X (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj')) x) =
      G θ (pullLift a0 X (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj')) x) :=
    hmain' θ _
  show pullProj a0 Y (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj')) (evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g' ((θ.comp κj').comp ρ'') rfl rfl
      (pullLift a0 X (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj')) x)) = F θ x
  rw [key]
  show pullProj a0 Y (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj'))
      (pullLift a0 Y (θ.comp ((κj'.comp ρ'').comp ρ)) (hθ0 θ) (F θ (pullProj a0 X (θ.comp ((κj'.comp ρ'').comp ρ)) (hθ0 θ)
        (pullLift a0 X (((θ.comp κj').comp ρ'').comp ρ) (hω (θ.comp κj')) x)))) = F θ x
  erw [pullProj_pullLift, pullProj_pullLift]

/-- **Spreading out a natural family of point homomorphisms.** -/
theorem exists_spread_pts_hom {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K']
    (X Y : Over (Spec (CommRingCat.of Λ))) [GrpObj X] [GrpObj Y]
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom)
    (F : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt X (θ.comp (algebraMap Λ K')) →* PtsAt Y (θ.comp (algebraMap Λ K')))
    (hF : ∀ {T T' : Type u} [CommRing T] [CommRing T'] (θ : K' →+* T) (ρ : T →+* T')
      (θ' : K' →+* T') (h : ρ.comp θ = θ') (x : PtsAt X (θ.comp (algebraMap Λ K'))),
      F θ' (PtsAt.map X ρ (ringHom_comp_comp_eq _ h) x) =
        PtsAt.map Y ρ (ringHom_comp_comp_eq _ h) (F θ x)) :
    ∃ (i : Finset K')
      (τ : ∀ {T : Type u} [CommRing T] (ω : Algebra.adjoin Λ (i : Set K') →+* T),
        PtsAt X (ω.comp (algebraMap Λ (Algebra.adjoin Λ (i : Set K')))) →*
          PtsAt Y (ω.comp (algebraMap Λ (Algebra.adjoin Λ (i : Set K'))))),
      (∀ {T T' : Type u} [CommRing T] [CommRing T'] (ω : Algebra.adjoin Λ (i : Set K') →+* T)
        (ρ : T →+* T') (ω' : Algebra.adjoin Λ (i : Set K') →+* T') (h : ρ.comp ω = ω')
        (x : PtsAt X (ω.comp (algebraMap Λ (Algebra.adjoin Λ (i : Set K'))))),
        τ ω' (PtsAt.map X ρ (ringHom_comp_comp_eq _ h) x) =
          PtsAt.map Y ρ (ringHom_comp_comp_eq _ h) (τ ω x)) ∧
      ∀ {T : Type u} [CommRing T] (θ : K' →+* T)
        (x : PtsAt X (θ.comp (algebraMap Λ K'))),
        τ (θ.comp (Algebra.adjoin Λ (i : Set K')).val.toRingHom) x = F θ x :=
  by
  classical
  -- the system of stages
  let D := specAdjoinFinsetDiagramOver Λ K'
  let c := specAdjoinFinsetConeOver Λ K'
  have hc : IsLimit c := isLimit_specAdjoinFinsetConeOver Λ K'
  let A₀ := Algebra.adjoin Λ (((∅ : Finset K') : Finset K') : Set K')
  let a0 : Λ →+* A₀ := algebraMap Λ A₀
  let κ0 : A₀ →+* K' := A₀.val.toRingHom
  have hκ0a0 : κ0.comp a0 = algebraMap Λ K' := RingHom.ext fun _ => rfl
  have hθ0 : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      (θ.comp κ0).comp a0 = θ.comp (algebraMap Λ K') := fun θ => by
    rw [RingHom.comp_assoc, hκ0a0]
  -- generic datum on `X₀ = X_{A₀}`
  let G : ∀ {T : Type u} [CommRing T] (θ : K' →+* T),
      PtsAt (BbcG a0 X) (θ.comp κ0) → PtsAt (BbcG a0 Y) (θ.comp κ0) :=
    fun {T} _ θ y => pullLift a0 Y (θ.comp κ0) (hθ0 θ)
      (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) y))
  have hGmul : ∀ {T : Type u} [CommRing T] (θ : K' →+* T) (y y' : PtsAt (BbcG a0 X) (θ.comp κ0)),
      G θ (y * y') = G θ y * G θ y' := by
    intro T _ θ y y'
    show pullLift a0 Y (θ.comp κ0) (hθ0 θ) (F θ (pullProj a0 X (θ.comp κ0) (hθ0 θ) (y * y'))) = _
    rw [pullProj_mul, map_mul, pullLift_mul]
  obtain ⟨f, hf⟩ := exists_spread_stage_one X Y F hF a0 κ0 hθ0
  -- spreading `f` to a stage
  have hX0 : FinitePresentation (BbcG a0 X).hom := KLOS.E1.fp_pullback _ hX
  have hY0 : FinitePresentation (BbcG a0 Y).hom := KLOS.E1.fp_pullback _ hY
  haveI haff : ∀ {a b : (Finset K')ᵒᵖ} (t : a ⟶ b), IsAffineHom (D.map t) := fun t => by
    dsimp [D, specAdjoinFinsetDiagramOver]
    infer_instance
  obtain ⟨j, hij, g, α, β, hα, hβ, hrel⟩ :=
    AlgebraicGeometry.LimitDescent.exists_morphism_after_baseChange_of_small D c hc ∅
      (BbcG a0 X) (BbcG a0 Y) (KLOS.E1.compactSpace_of_fp D hX0)
      (KLOS.E1.quasiSeparatedSpace_of_fp D hX0) (KLOS.E1.compactSpace_of_fp D hY0)
      (KLOS.E1.quasiSeparatedSpace_of_fp D hY0) hX0.1 hY0.1 f
  let Aj := Algebra.adjoin Λ (j : Set K')
  let ρ : A₀ →+* Aj :=
    (Subalgebra.inclusion (R := Λ) (Algebra.adjoin_mono (by simp) :
      Algebra.adjoin Λ (((∅ : Finset K') : Finset K') : Set K') ≤ Algebra.adjoin Λ (j : Set K'))).toRingHom
  let κj : Aj →+* K' := Aj.val.toRingHom
  have hκ : κj.comp ρ = κ0 := RingHom.ext fun _ => rfl
  have h1 : ∀ {T : Type u} [CommRing T] (θ : K' →+* T), (θ.comp κj).comp ρ = θ.comp κ0 :=
    fun θ => by rw [RingHom.comp_assoc, hκ]
  have hmain : ∀ {T : Type u} [CommRing T] (θ : K' →+* T) (y : PtsAt (BbcG a0 X) (θ.comp κ0)),
      evalOmega κ0 κ0 (BbcG a0 X) (BbcG a0 Y) f θ rfl rfl y =
        evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g (θ.comp κj) (h1 θ) (h1 θ) y :=
    fun θ y => evalOmega_eq_of_rel ρ κj κ0 hκ (BbcG a0 X) (BbcG a0 Y) f g α β hα hβ hrel θ y
  let g' : BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y) := g
  have hmain' : ∀ {T : Type u} [CommRing T] (θ : K' →+* T) (y : PtsAt (BbcG a0 X) (θ.comp κ0)),
      evalOmega ρ ρ (BbcG a0 X) (BbcG a0 Y) g' (θ.comp κj) (h1 θ) (h1 θ) y = G θ y :=
    fun θ y => (hmain θ y).symm.trans (hf θ y)
  -- on `K'`-algebra points the stage morphism is `G`
  have hproj : ∀ {T : Type u} [CommRing T] (θ : K' →+* T)
      (z : PtsAt (BbcG ρ (BbcG a0 X)) (θ.comp κj)),
      pullProj ρ (BbcG a0 Y) (θ.comp κj) (h1 θ) (z ≫ g') =
        G θ (pullProj ρ (BbcG a0 X) (θ.comp κj) (h1 θ) z) := by
    intro T _ θ z
    have := hmain' θ (pullProj ρ (BbcG a0 X) (θ.comp κj) (h1 θ) z)
    rw [← this]
    unfold evalOmega
    rw [pullLift_pullProj]
  have hKmul : ∀ {T : Type u} [CommRing T] (θ : K' →+* T)
      (z₁ z₂ : PtsAt (BbcG ρ (BbcG a0 X)) (θ.comp κj)),
      (z₁ * z₂) ≫ g' = (z₁ ≫ g') * (z₂ ≫ g') := by
    intro T _ θ z₁ z₂
    apply pullProj_injective ρ (BbcG a0 Y) (θ.comp κj) (h1 θ)
    rw [pullProj_mul, hproj, hproj, hproj, pullProj_mul, hGmul]
  -- faithfulness: multiplicativity of `g'` after a further shrinking
  have hXj : FinitePresentation (BbcG ρ (BbcG a0 X)).hom := KLOS.E1.fp_pullback _ hX0
  have hYj : FinitePresentation (BbcG ρ (BbcG a0 Y)).hom := KLOS.E1.fp_pullback _ hY0
  have hU : FinitePresentation (BbcG ρ (BbcG a0 X) ⊗ BbcG ρ (BbcG a0 X)).hom :=
    KLOS.E1.fp_tensor hXj hXj
  let u : BbcG ρ (BbcG a0 X) ⊗ BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y) :=
    (fst _ _ ≫ g') * (snd _ _ ≫ g')
  let v : BbcG ρ (BbcG a0 X) ⊗ BbcG ρ (BbcG a0 X) ⟶ BbcG ρ (BbcG a0 Y) :=
    (fst _ _ * snd _ _) ≫ g'
  have hfg : (Over.pullback (c.π.app (Opposite.op j))).map u =
      (Over.pullback (c.π.app (Opposite.op j))).map v := by
    show (Over.pullback (Spec.map (CommRingCat.ofHom κj))).map u =
      (Over.pullback (Spec.map (CommRingCat.ofHom κj))).map v
    exact baseChange_mul_eq_of_pts_mul ρ κj (BbcG a0 X) (BbcG a0 Y) g' hKmul
  obtain ⟨j', hjj', hT⟩ :=
    AlgebraicGeometry.LimitDescent.eventually_eq_of_baseChange_eq_of_small D c hc j
      (BbcG ρ (BbcG a0 X) ⊗ BbcG ρ (BbcG a0 X)) (BbcG ρ (BbcG a0 Y))
      (KLOS.E1.compactSpace_of_fp D hU) (KLOS.E1.quasiSeparatedSpace_of_fp D hU)
      (KLOS.E1.compactSpace_of_fp D hYj) (KLOS.E1.quasiSeparatedSpace_of_fp D hYj)
      hU.1 hYj.1 u v hfg
  let Aj' := Algebra.adjoin Λ (j' : Set K')
  let ρ'' : Aj →+* Aj' :=
    (Subalgebra.inclusion (R := Λ) (Algebra.adjoin_mono (Finset.coe_subset.2 hjj') :
      Algebra.adjoin Λ (j : Set K') ≤ Algebra.adjoin Λ (j' : Set K'))).toRingHom
  let κj' : Aj' →+* K' := Aj'.val.toRingHom
  have hmul'' : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T)
      (z₁ z₂ : PtsAt (BbcG ρ (BbcG a0 X)) (ω.comp ρ'')),
      (z₁ * z₂) ≫ g' = (z₁ ≫ g') * (z₂ ≫ g') := by
    intro T _ ω z₁ z₂
    exact mul_comp_of_baseChange_eq ρ'' g' hT ω rfl z₁ z₂
  have hω : ∀ {T : Type u} [CommRing T] (ω : Aj' →+* T),
      ((ω.comp ρ'').comp ρ).comp a0 = ω.comp (algebraMap Λ Aj') := fun ω => RingHom.ext fun _ => rfl
  refine ⟨j', fun {T} _ ω => MonoidHom.mk' (spreadTau X Y a0 ρ ρ'' _ hω g' ω)
    (spreadTau_mul X Y a0 ρ ρ'' _ hω g' hmul'' ω), spreadTau_nat X Y a0 ρ ρ'' _ hω g', ?_⟩
  intro T _ θ x
  exact spreadTau_restrict X Y F a0 κ0 hθ0 ρ κj hκ h1 j' ρ'' rfl hω g' hmain' θ x

end KLOS.Descent.E123

end
