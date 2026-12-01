module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase.Model

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# ULA basic layer III: pushforward along finite morphisms

`IsIsoRestriction` and local acyclicity of finite pushforwards
(`isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite`).
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section CoordinateModel

section PushforwardAssembly

/-- Restriction of unbounded derived global sections along `c : T ⟶ Z` is invertible at `M`. -/
def IsIsoRestriction {Z T : Scheme.{u}} (c : T ⟶ Z) (M : smallEtaleDerivedCategory Z) : Prop :=
  haveI := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor Z
  haveI := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T
  IsIso ((smallEtaleDerivedGlobalSectionsRestriction c).app M)

theorem isIsoRestriction_congr_iso {Z T : Scheme.{u}} (c : T ⟶ Z) {M M' : smallEtaleDerivedCategory Z}
    (i : M ≅ M') : IsIsoRestriction c M ↔ IsIsoRestriction c M' := by
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor Z
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T
  exact NatTrans.isIso_app_iff_of_iso _ i

/-- A functor inverts the unit of `c⁻¹ ⊣ Rc_*` (proper base change development) at `N` exactly when
it inverts the unit of `smallEtaleDerivedAdjunctionAb c` (copied from `AxiomMath/Stacks`, where it
is private). -/
theorem isIso_map_etaleAbelianDerivedAdjunction_unit_app_iff' {Z T : Scheme.{u}}
    (c : T ⟶ Z) (N : smallEtaleDerivedCategory Z) {E : Type*} [Category E]
    (F : smallEtaleDerivedCategory Z ⥤ E) :
    IsIso (F.map ((etaleAbelianDerivedAdjunction.{u, 0} c).unit.app N)) ↔
      IsIso (F.map ((smallEtaleDerivedAdjunctionAb c).unit.app N)) := by
  let D₂ : etaleAbelianDerivedInverseImage.{u, 0} c ⊣ smallEtaleDerivedPushforwardAb c :=
    etaleAbelianDerivedAdjunction.{u, 0} c
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (smallEtaleDerivedAdjunctionAb c) D₂ N
  have h : F.map (D₂.unit.app N) = F.map ((smallEtaleDerivedAdjunctionAb c).unit.app N) ≫
      F.map ((smallEtaleDerivedPushforwardAb c).map
        ((Adjunction.leftAdjointUniq (smallEtaleDerivedAdjunctionAb c) D₂).hom.app N)) := by
    rw [← Functor.map_comp, hu]
  change IsIso (F.map (D₂.unit.app N)) ↔ _
  rw [h, isIso_comp_right_iff]

/-- **Restriction of derived sections along the base change of a finite morphism**: for a cartesian
square `X' → Y`, `X' → T`, `p : Y ⟶ S` finite, `x : T ⟶ S`, restriction along `i : X' ⟶ Y` is
invertible at `M` iff restriction along `x` is invertible at `p_* M` (finite base change +
`RΓ(S, p_* -) = RΓ(Y, -)`; the argument of
`Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_isIso_baseChange`). -/
theorem isIsoRestriction_iff_pushforward_of_isPullback {S Y X' T : Scheme.{u}} (p : Y ⟶ S)
    [IsFinite p] (x : T ⟶ S) (i : X' ⟶ Y) (q : X' ⟶ T) (sq : IsPullback i q p x)
    (M : smallEtaleDerivedCategory Y) :
    IsIsoRestriction i M ↔ IsIsoRestriction x ((smallEtaleDerivedPushforwardAb p).obj M) := by
  haveI : IsFinite q := MorphismProperty.of_isPullback sq ‹IsFinite p›
  haveI hbc : IsIso ((etaleAbelianDerivedBaseChange.{u, 0} p x i q sq.w).app M) := by
    haveI := isIso_etaleAbelianDerivedBaseChange_of_isIso_etaleAbelianBaseChange p x i q sq.w
      (isIso_etaleAbelianBaseChange_of_isFinite_unconditional p x i q sq)
    infer_instance
  unfold IsIsoRestriction
  rw [smallEtaleDerivedGlobalSectionsRestriction_app, smallEtaleDerivedGlobalSectionsRestriction_app,
    isIso_comp_right_iff, isIso_comp_right_iff, isIso_smallEtaleDerivedGlobalSections_map_iff p,
    ← isIso_map_etaleAbelianDerivedAdjunction_unit_app_iff' x _ (smallEtaleDerivedGlobalSections S)]
  have h1 := isIso_map_etaleAbelianDerivedAdjunction_unit_app_iff' i M
    (smallEtaleDerivedPushforwardAb p ⋙ smallEtaleDerivedGlobalSections S)
  simp only [Functor.comp_map] at h1
  rw [← h1]
  have hm := etaleAbelianDerivedAdjunction_unit_app_comp_map_etaleAbelianDerivedBaseChange.{u, 0}
    p x i q sq.w (i ≫ p) rfl sq.w M
  have h4 := congrArg (smallEtaleDerivedGlobalSections S).map hm
  simp only [Functor.map_comp] at h4
  have e1 : IsIso ((smallEtaleDerivedGlobalSections S).map
      ((etaleAbelianDerivedDirectImage.{u, 0} x).map
        ((etaleAbelianDerivedBaseChange.{u, 0} p x i q sq.w).app M))) := inferInstance
  have e2 : IsIso ((smallEtaleDerivedGlobalSections S).map
      ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} i p (i ≫ p) rfl).inv.app
        ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M)) ≫
      (smallEtaleDerivedGlobalSections S).map
        ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} q x (i ≫ p) sq.w).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M))) := inferInstance
  refine (@isIso_comp_right_iff _ _ _ _ _ _ _ e2).symm.trans ?_
  have h5 : (smallEtaleDerivedGlobalSections S).map
        ((smallEtaleDerivedPushforwardAb p).map ((etaleAbelianDerivedAdjunction i).unit.app M)) ≫
      ((smallEtaleDerivedGlobalSections S).map
        ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} i p (i ≫ p) rfl).inv.app
          ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M)) ≫
      (smallEtaleDerivedGlobalSections S).map
        ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} q x (i ≫ p) sq.w).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M))) =
      (smallEtaleDerivedGlobalSections S).map
        ((etaleAbelianDerivedAdjunction.{u, 0} x).unit.app
          ((smallEtaleDerivedPushforwardAb p).obj M)) ≫
      (smallEtaleDerivedGlobalSections S).map
        ((etaleAbelianDerivedDirectImage.{u, 0} x).map
          ((etaleAbelianDerivedBaseChange.{u, 0} p x i q sq.w).app M)) := h4.symm
  refine (iff_of_eq (congrArg IsIso h5)).trans ?_
  exact @isIso_comp_right_iff _ _ _ _ _ _ _ e1

/-- **Restriction of derived sections for a finite pushforward** (finite base change +
`RΓ(Q, f'_* N) = RΓ(P, N)`): for `f : X' ⟶ Y'` finite, `e : Q ⟶ Y'`, `P = X' ×_{Y'} Q`,
`c : F ⟶ Q` and `P' = P ×_Q F`, restriction along `c` is invertible at `e⁻¹ f_* K` iff restriction
along `P' ⟶ P` is invertible at `(P ⟶ X')⁻¹ K`. -/
theorem isIsoRestriction_pullback_pushforward_iff {X' Y' Q F : Scheme.{u}} (f : X' ⟶ Y') [IsFinite f]
    (e : Q ⟶ Y') (c : F ⟶ Q) (K : smallEtaleDerivedCategory X') :
    IsIsoRestriction c ((smallEtaleDerivedPullbackAb e).obj ((smallEtaleDerivedPushforwardAb f).obj K)) ↔
      IsIsoRestriction (pullback.fst (pullback.snd f e) c)
        ((smallEtaleDerivedPullbackAb (pullback.fst f e)).obj K) := by
  haveI : IsFinite (pullback.snd f e) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f e) ‹IsFinite f›
  rw [isIsoRestriction_iff_pushforward_of_isPullback (pullback.snd f e) c _ _
    (IsPullback.of_hasPullback (pullback.snd f e) c)]
  have sq := IsPullback.of_hasPullback f e
  have hB : IsIso ((etaleAbelianDerivedBaseChange.{u, u + 1} f e (pullback.fst f e) (pullback.snd f e)
      sq.w).app K) := by
    haveI := isIso_etaleAbelianDerivedBaseChange_of_isIso_etaleAbelianBaseChange f e
      (pullback.fst f e) (pullback.snd f e) sq.w
      (isIso_etaleAbelianBaseChange_of_isFinite_unconditional f e
        (pullback.fst f e) (pullback.snd f e) sq)
    infer_instance
  haveI : IsIso ((smallEtaleUnboundedDerivedBaseChangeAb f e
      (pullback.fst f e) (pullback.snd f e) sq.w).app K) := by
    rw [smallEtaleUnboundedDerivedBaseChangeAb_app]
    have hA : IsIso ((smallEtaleDerivedPullbackAbIsoEtaleAbelianDerivedInverseImage e).hom.app
        ((smallEtaleDerivedPushforwardAb f).obj K)) := inferInstance
    have hC : IsIso ((smallEtaleDerivedPushforwardAb (pullback.snd f e)).map
        ((smallEtaleDerivedPullbackAbIsoEtaleAbelianDerivedInverseImage (pullback.fst f e)).inv.app
          K)) := Functor.map_isIso _ _
    exact IsIso.comp_isIso' hA (IsIso.comp_isIso' hB hC)
  exact (isIsoRestriction_congr_iso c (asIso ((smallEtaleUnboundedDerivedBaseChangeAb f e
    (pullback.fst f e) (pullback.snd f e) sq.w).app K)))

/-- **Restriction of derived sections is computed on a finite disjoint union**: if `P = ⨿ Z_j` and
`T_j = T ×_P Z_j`, restriction along `c : T ⟶ P` is invertible at `N` iff restriction along each
`T_j ⟶ Z_j` is invertible at `ι_j⁻¹ N` (additivity of `RΓ` over finite coproducts). -/
theorem isIsoRestriction_iff_of_isColimit {P T : Scheme.{u}} {J : Type u} [Finite J]
    (Z : J → Scheme.{u}) (ι : ∀ j, Z j ⟶ P) (hι : IsColimit (Cofan.mk P ι)) (c : T ⟶ P)
    (Tj : J → Scheme.{u}) (g : ∀ j, Tj j ⟶ T) (cj : ∀ j, Tj j ⟶ Z j)
    (hpb : ∀ j, IsPullback (g j) (cj j) c (ι j)) (N : smallEtaleDerivedCategory P) :
    IsIsoRestriction c N ↔
      ∀ j, IsIsoRestriction (cj j) ((smallEtaleDerivedPullbackAb (ι j)).obj N) := by
  have hT := (nonempty_isColimit_cofan_pullback Z ι hι c Tj g cj hpb).some
  have fanP := (nonempty_isLimit_fan_derivedGlobalSections Z ι hι N).some
  have fanT := (nonempty_isLimit_fan_derivedGlobalSections Tj g hT
    ((smallEtaleDerivedPullbackAb c).obj N)).some
  have hw : ∀ j, g j ≫ c = cj j ≫ ι j := fun j => (hpb j).w
  set a : ∀ j, (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (g j)).obj ((smallEtaleDerivedPullbackAb c).obj N)) ⟶
      (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (g j ≫ c)).obj N) := fun j =>
    (smallEtaleDerivedGlobalSections (Tj j)).map
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso (g j) c)).hom.app N)
    with ha
  set b : ∀ j, (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (cj j)).obj ((smallEtaleDerivedPullbackAb (ι j)).obj N)) ⟶
      (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (cj j ≫ ι j)).obj N) := fun j =>
    (smallEtaleDerivedGlobalSections (Tj j)).map
      ((smallEtaleDerivedPullbackAbCompIsoQhLift
        (smallEtalePullbackAbCompIso (cj j) (ι j))).hom.app N) with hb
  set E : ∀ j, (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (cj j ≫ ι j)).obj N) ⟶
      (smallEtaleDerivedGlobalSections (Tj j)).obj
        ((smallEtaleDerivedPullbackAb (g j ≫ c)).obj N) := fun j =>
    (smallEtaleDerivedGlobalSections (Tj j)).map (eqToHom (by rw [hw j])) with hE
  have hrel : ∀ j, (smallEtaleDerivedGlobalSectionsRestriction c).app N ≫
      (smallEtaleDerivedGlobalSectionsRestriction (g j)).app
        ((smallEtaleDerivedPullbackAb c).obj N) ≫ a j =
      (smallEtaleDerivedGlobalSectionsRestriction (ι j)).app N ≫
        (smallEtaleDerivedGlobalSectionsRestriction (cj j)).app
          ((smallEtaleDerivedPullbackAb (ι j)).obj N) ≫ b j ≫ E j := by
    intro j
    have h3 := smallEtaleDerivedGlobalSectionsRestriction_congr (hw j) N
    rw [smallEtaleDerivedGlobalSectionsRestriction_comp_app,
      smallEtaleDerivedGlobalSectionsRestriction_comp_app] at h3
    simp only [Category.assoc] at h3 ⊢
    exact h3
  unfold IsIsoRestriction
  have key := isIso_iff_of_isLimit_fan _ _ fanP fanT
    ((smallEtaleDerivedGlobalSectionsRestriction c).app N)
    (fun j => (smallEtaleDerivedGlobalSectionsRestriction (cj j)).app
      ((smallEtaleDerivedPullbackAb (ι j)).obj N) ≫ b j ≫ E j ≫ inv (a j)) (fun j => by
      have : IsIso (a j) := by rw [ha]; infer_instance
      rw [← cancel_mono (a j)]
      simpa [Category.assoc] using hrel j)
  refine key.trans (forall_congr' fun j => ?_)
  have : IsIso (a j) := by rw [ha]; infer_instance
  have : IsIso (b j) := by rw [hb]; infer_instance
  have : IsIso (E j) := by rw [hE]; infer_instance
  simp

/-- Restriction of derived sections along a composite with an isomorphism on the source. -/
theorem isIsoRestriction_iso_comp_iff {Z T T' : Scheme.{u}} (e : T' ⟶ T) [IsIso e] (c : T ⟶ Z)
    (M : smallEtaleDerivedCategory Z) :
    IsIsoRestriction (e ≫ c) M ↔ IsIsoRestriction c M := by
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor Z
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor T'
  haveI : IsIso (smallEtaleDerivedGlobalSectionsRestriction e) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction e
  unfold IsIsoRestriction
  rw [smallEtaleDerivedGlobalSectionsRestriction_comp]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp]
  rw [← Category.assoc, isIso_comp_right_iff, isIso_comp_right_iff]

/-- Transport of a geometric point of a strict henselization along an equality of the points. -/
abbrev geometricPointCast {S' : Scheme.{u}} (B : BigEtaleSite.{u}) (hS : B.Contains S')
    {s s' : GeometricPoint S'} (e : s = s')
    (t : GeometricPoint (strictHenselization B S' hS s)) :
    GeometricPoint (strictHenselization B S' hS s') :=
  ⟨t.residueField, t.hom ≫ eqToHom (congrArg (strictHenselization B S' hS) e)⟩

theorem isPullback_eqToHom {A A' : Scheme.{u}} (e : A = A') {T0 Xs : Scheme.{u}} (u : T0 ⟶ A)
    (v : Xs ⟶ A) :
    IsPullback (pullback.fst u v) (pullback.snd u v) (u ≫ eqToHom e) (v ≫ eqToHom e) := by
  subst e
  simpa using IsPullback.of_hasPullback u v

/-- The component of the finite-fibre decomposition at one `x`: the variety of vanishing cycles
`F_{x,t}` is the pullback of the closed fibre piece along `P' ⟶ P`. -/
theorem exists_pullback_finiteFibrePiece {X' Y' S' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (hS : B.Contains S')
    (f : X' ⟶ Y') (h : Y' ⟶ S') (K : smallEtaleDerivedCategory X')
    (y : GeometricPoint Y') (x : GeometricPoint X') (hxy : x.map f = y)
    (t : GeometricPoint (strictHenselization B S' hS (y.map h)))
    (e : y.map h = x.map (f ≫ h)) :
    ∃ (Tj : Scheme.{u}) (g : Tj ⟶ pullback (pullback.snd f (strictHenselizationToBase B Y' hY y))
        (vanishingCyclesFibreToStrictHenselization B hY hS h y t))
      (cj : Tj ⟶ strictHenselization B X' hX x),
      IsPullback g cj (pullback.fst (pullback.snd f (strictHenselizationToBase B Y' hY y))
        (vanishingCyclesFibreToStrictHenselization B hY hS h y t))
        (finiteFibreStrictHenselizationPiece B hX hY f y x hxy) ∧
      (IsIsoRestriction cj ((smallEtaleDerivedPullbackAb
          (finiteFibreStrictHenselizationPiece B hX hY f y x hxy)).obj
          ((smallEtaleDerivedPullbackAb (pullback.fst f (strictHenselizationToBase B Y' hY y))).obj K)) ↔
        IsIso ((vanishingCyclesFibreMap B hX hS (f ≫ h) x (geometricPointCast B hS e t)).app K)) := by
  subst hxy
  set t' := geometricPointCast B hS e t with ht'
  set sqx := strictHenselizationSquareMap B hX hS (f ≫ h) x with hsqx
  set sqf := strictHenselizationSquareMap B hX hY f x with hsqf
  set sqy := strictHenselizationSquareMap B hY hS h (x.map f) with hsqy
  set piece := finiteFibreStrictHenselizationPiece B hX hY f (x.map f) x rfl with hpiece
  have e' := geometricPoint_map_comp x f h
  set eS := eqToHom (congrArg (strictHenselization B S' hS) e') with heS
  have hsq : sqx ≫ eS = sqf ≫ sqy := strictHenselizationSquareMap_comp_eqToHom B hX hY hS f h x
  have ht : t'.hom ≫ eS = t.hom := by
    show (t.hom ≫ eqToHom (congrArg (strictHenselization B S' hS) e)) ≫ eS = t.hom
    simp [heS]
  have hpiece_fst : piece ≫ pullback.fst f (strictHenselizationToBase B Y' hY (x.map f)) =
      strictHenselizationToBase B X' hX x := pullback.lift_fst _ _ _
  have hpiece_snd : piece ≫ pullback.snd f (strictHenselizationToBase B Y' hY (x.map f)) = sqf :=
    pullback.lift_snd _ _ _
  let m : pullback t'.hom sqx ⟶ pullback t.hom sqy :=
    pullback.map t'.hom sqx t.hom sqy (𝟙 _) sqf eS (by rw [← ht]; simp) hsq
  have hm_snd : m ≫ pullback.snd t.hom sqy = pullback.snd t'.hom sqx ≫ sqf := by
    simp [m]
  have hm_fst : m ≫ pullback.fst t.hom sqy = pullback.fst t'.hom sqx := by
    simp [m]
  have hpb1 : IsPullback (pullback.fst t'.hom sqx) (pullback.snd t'.hom sqx) t.hom (sqf ≫ sqy) := by
    have := isPullback_eqToHom (congrArg (strictHenselization B S' hS) e') t'.hom sqx
    rwa [← heS, ht, hsq] at this
  have hpb2 : IsPullback m (pullback.snd t'.hom sqx) (pullback.snd t.hom sqy) sqf := by
    refine IsPullback.of_right (h₁₂ := pullback.fst t.hom sqy) ?_ ?_
      (IsPullback.of_hasPullback t.hom sqy)
    · rw [hm_fst]; exact hpb1
    · exact hm_snd
  let g : pullback t'.hom sqx ⟶
      pullback (pullback.snd f (strictHenselizationToBase B Y' hY (x.map f)))
        (pullback.snd t.hom sqy) :=
    pullback.lift (pullback.snd t'.hom sqx ≫ piece) m
      (by rw [Category.assoc, hpiece_snd]; exact hm_snd.symm)
  have hg1 : g ≫ pullback.fst _ _ = pullback.snd t'.hom sqx ≫ piece := pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd _ _ = m := pullback.lift_snd _ _ _
  refine ⟨_, g, pullback.snd t'.hom sqx, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := pullback.snd _ _) ?_ hg1
      (IsPullback.of_hasPullback (pullback.snd f (strictHenselizationToBase B Y' hY (x.map f)))
        (pullback.snd t.hom sqy)).flip
    rw [hg2, hpiece_snd]; exact hpb2
  · have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor
      (vanishingCyclesFibre B hX hS (f ≫ h) x t')
    refine Iff.trans ?_ (isIso_vanishingCyclesMap_app_iff B X' hX x
      (vanishingCyclesFibreToStrictHenselization B hX hS (f ≫ h) x t') K).symm
    refine isIsoRestriction_congr_iso _ ?_
    exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
        (smallEtalePullbackAbCompIso piece (pullback.fst f (strictHenselizationToBase B Y' hY (x.map f))))).app K ≪≫
      eqToIso (congrArg (fun m : strictHenselization B X' hX x ⟶ X' =>
        (smallEtaleDerivedPullbackAb m).obj K)
        (hpiece_fst.trans (Category.id_comp _).symm)))

end PushforwardAssembly

/-- **Local acyclicity at `y` for finite pushforward, given the decomposition of the finite fibre**:
if `X' ×_{Y'} 𝒪^{sh}_{Y',y} = ⨿_j 𝒪^{sh}_{X',x_j}` and `f ≫ h` is locally acyclic at each `x_j`
relative to `K`, then `h` is locally acyclic at `y` relative to `f_* K`. (Finite base change
`π^* f_* K = f'_* π'^* K`, additivity of `RΓ` over coproducts, and `α_{f_*K,y,t} = ⊕ α_{K,x_j,t}`.) -/
theorem isLocallyAcyclicAt_pushforward_of_isColimit {X' Y' S' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (hS : B.Contains S')
    (f : X' ⟶ Y') [IsFinite f] (h : Y' ⟶ S') (K : smallEtaleDerivedCategory X')
    (y : GeometricPoint Y') (J : Type u) [Finite J] (x : J → GeometricPoint X')
    (hx : ∀ j, (x j).map f = y)
    (hcol : IsColimit (Cofan.mk (pullback f (strictHenselizationToBase B Y' hY y))
        fun j => finiteFibreStrictHenselizationPiece B hX hY f y (x j) (hx j)))
    (hK : ∀ j, IsLocallyAcyclicAt B hX hS (f ≫ h) K (x j)) :
    IsLocallyAcyclicAt B hY hS h ((smallEtaleDerivedPushforwardAb f).obj K) y := by
  intro t
  have hA := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor (strictHenselization B Y' hY y)
  have hcrit : IsIso ((vanishingCyclesFibreMap B hY hS h y t).app
      ((smallEtaleDerivedPushforwardAb f).obj K)) ↔
      IsIsoRestriction (vanishingCyclesFibreToStrictHenselization B hY hS h y t)
        ((smallEtaleDerivedPullbackAb (strictHenselizationToBase B Y' hY y)).obj
          ((smallEtaleDerivedPushforwardAb f).obj K)) := by
    exact (isIso_vanishingCyclesMap_app_iff B Y' hY y
      (vanishingCyclesFibreToStrictHenselization B hY hS h y t)
      ((smallEtaleDerivedPushforwardAb f).obj K)).trans
      (isIsoRestriction_congr_iso _ (eqToIso (congrArg (fun m : strictHenselization B Y' hY y ⟶ Y' =>
      (smallEtaleDerivedPullbackAb m).obj ((smallEtaleDerivedPushforwardAb f).obj K))
      (Category.id_comp (strictHenselizationToBase B Y' hY y))))).symm
  have he : ∀ j, y.map h = (x j).map (f ≫ h) := fun j => by
    rw [geometricPoint_map_comp, hx j]
  choose Tj g cj hpb hiff using fun j =>
    exists_pullback_finiteFibrePiece B hX hY hS f h K y (x j) (hx j) t (he j)
  rw [hcrit, isIsoRestriction_pullback_pushforward_iff f (strictHenselizationToBase B Y' hY y) _ K,
    isIsoRestriction_iff_of_isColimit (fun j => strictHenselization B X' hX (x j))
      (fun j => finiteFibreStrictHenselizationPiece B hX hY f y (x j) (hx j)) hcol _ Tj g cj hpb]
  exact fun j => (hiff j).2 (hK j _)

/-- **Local acyclicity at a geometric point `y` for finite pushforward**: if `f : X' ⟶ Y'` is finite and
`f ≫ h` is locally acyclic relative to `K` at every geometric point `x` of `X'` lying over `y`, then `h` is
locally acyclic relative to `f_* K` at `y`.  Proof: `X' ×_{Y'} Y'_{(y)}` is a finite disjoint union of the
`X'_{(x)}`, `x ↦ y` (Stacks 04GG), so both `(f_*K)_y` and `RΓ(F_{y,t}, f_*K)` decompose accordingly and
`α_{f_*K,y,t}` is the product of the `α_{K,x,t}` (using `f_*` exact for `f` finite). -/
theorem isLocallyAcyclicAt_pushforward_of_isFinite {X' Y' S' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (hS : B.Contains S')
    (f : X' ⟶ Y') [IsFinite f] (h : Y' ⟶ S') (K : smallEtaleDerivedCategory X')
    (y : GeometricPoint Y')
    (hK : ∀ x : GeometricPoint X', x.map f = y → IsLocallyAcyclicAt B hX hS (f ≫ h) K x) :
    IsLocallyAcyclicAt B hY hS h ((smallEtaleDerivedPushforwardAb f).obj K) y := by
  obtain ⟨J, _, x, hx, ⟨hcol⟩⟩ := exists_finiteFibreStrictHenselization_isColimit B hX hY f y
  exact isLocallyAcyclicAt_pushforward_of_isColimit B hX hY hS f h K y J x hx hcol
    fun j => hK (x j) (hx j)

/-- **Local acyclicity for finite pushforward** (the pointwise statement): for `f : X' ⟶ Y'` finite and
`h : Y' ⟶ S'`, if `f ≫ h` is locally acyclic relative to `K` then `h` is locally acyclic relative to
`f_* K`. Proof: for a geometric point `y` of `Y'` and `t` of `Spec 𝒪^{sh}_{S',h y}`, `X' ×_{Y'} Y'_{(y)}`
is a finite disjoint union of the `X'_{(x)}`, `x ↦ y` (Stacks 04GG), both `(f_*K)_y` and
`RΓ(Y'_{(y)} ×_{S'} t, f_*K)` decompose accordingly, and `α_{f_*K,y,t}` is the product of the
`α_{K,x,t}` (using `f_*` exact for `f` finite). -/
theorem isLocallyAcyclicRelative_pushforward_of_isFinite {X' Y' S' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (hS : B.Contains S')
    (f : X' ⟶ Y') [IsFinite f] (h : Y' ⟶ S') (h' : X' ⟶ S') (_ : f ≫ h = h') (K : smallEtaleDerivedCategory X')
    (hK : IsLocallyAcyclicRelative B hX hS h' K) :
    IsLocallyAcyclicRelative B hY hS h ((smallEtaleDerivedPushforwardAb f).obj K) := by
  subst_vars
  intro y
  exact isLocallyAcyclicAt_pushforward_of_isFinite B hX hY hS f h K y fun x _ => hK x

/-- **Finite pushforward preserves ULA** (SGA 4½ [Th. finitude] 2.16 for proper maps; the finite case is
elementary): if `f` is finite and `f ≫ g` is ULA relative to `K`, then `g` is ULA relative to `f_* K`.
Proof: for a geometric point `y` of `Y`, `X ×_Y Y_(y) = ⊔_{x ↦ y} X_(x)` (finite over strictly henselian,
Stacks 04GG/03QP), and likewise after `×_S t`; so the map `α_{f_*K, y}` is the product of the maps
`α_{K, x}`. Finiteness is stable under base change, giving the universal version. -/
theorem isUniversallyLocallyAcyclicRelative_pushforward_of_isFinite {X Y S : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (g : Y ⟶ S) (K : smallEtaleDerivedCategory X)
    (h : IsUniversallyLocallyAcyclicRelative (f ≫ g) K) :
    IsUniversallyLocallyAcyclicRelative g ((smallEtaleDerivedPushforwardAb f).obj K) := by
  intro S' g' B hY' hS'
  haveI := small_pair.{u} (pullback (f ≫ g) g') (pullback g g')
  haveI := small_pair.{u} S' (pullback g g')
  let B₂ : BigEtaleSite.{u} := BigEtaleSite.ofSet {pullback (f ≫ g) g', pullback g g', S'}
  have hX'' : B₂.Contains (pullback (f ≫ g) g') := BigEtaleSite.contains_ofSet _ (by simp)
  have hY'₂ : B₂.Contains (pullback g g') := BigEtaleSite.contains_ofSet _ (by simp)
  have hS'₂ : B₂.Contains S' := BigEtaleSite.contains_ofSet _ (by simp)
  have h1 := h S' g' B₂ hX'' hS'₂
  rw [← isLocallyAcyclicRelative_iff_of_sites B₂ B hY'₂ hS'₂ hY' hS']
  have e := pullbackPushforwardIso f g g' K
  exact (isLocallyAcyclicRelative_congr_iso B₂ hY'₂ hS'₂ _ e).2
    (isLocallyAcyclicRelative_pushforward_of_isFinite B₂ hX'' hY'₂ hS'₂
      (finitePullbackLift f g g') (pullback.snd g g') _
      (pullbackLift_comp f g g') _ h1)


end CoordinateModel

end ChowlaDraft.Pencil
