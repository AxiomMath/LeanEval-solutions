module

public import StacksFrontier.AlgebraicGeometry.NodalContraction.SmoothAt
public import StacksFrontier.AlgebraicGeometry.Closure.Condition2
public import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.OpenImmersionFiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.FiberCotangentIdentification.Fiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
public import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveChart
public import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphHelpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField

set_option maxSynthPendingDepth 3

/-!
# Generic smoothness of a family of curves over `ℙᵐ` (helpers for `exists_smooth_open`)

Let `q : X' ⟶ S` be a proper morphism of integral schemes with `S` locally Noetherian, `X'`
normal and the generic fibre of dimension at most one, over the generic point of `S` with
perfect residue field.  Then there is an open `V ∋ η` such that `q ∣_ V'` is smooth of relative
dimension one for every open `V' ≤ V`.

Proof: generic flatness gives a dense open `U₁` over which `q` is flat; a point `x` over `η` has
`𝒪_{X',x}` equal to the local ring of the generic fibre, a normal Noetherian local domain of
dimension `≤ 1`, hence a DVR, hence regular, hence the generic fibre is smooth at `x`
(`smoothAt_locus_eq_regular_locus`); flat plus smooth fibre gives `q` smooth at `x`
(`condition2_imp_condition1`).  The set of points where `q` is not smooth is closed, its image is
closed (`q` proper) and misses `η`; its complement is `V`.  Relative dimension one: the relative
dimension of a smooth morphism with irreducible source is locally constant, so constant, and
equals the dimension of the generic fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order

universe u

namespace KLOS.Ji.SP

theorem topologicalKrullDim_eq_krullDim' (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X := by
  rw [topologicalKrullDim]
  exact Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

theorem isRegularLocalRing_fibre_stalk {X S : Scheme.{u}} [IsIntegral S] (q : X ⟶ S) (x : X)
    (hx : q x = genericPoint S) [IsLocallyNoetherian X]
    (hnorm : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
    (hdim : topologicalKrullDim (q.fiber (q x)) ≤ 1) :
    IsRegularLocalRing ((q.fiber (q x)).presheaf.stalk (q.asFiber x)) := by
  have hfield : IsField (S.presheaf.stalk (q x)) := by
    rw [hx]
    exact isField_stalk_of_closure_mem_irreducibleComponents S _
      (by simp [irreducibleComponents_eq_singleton])
  have hmax : IsLocalRing.maximalIdeal (S.presheaf.stalk (q x)) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  letI : Algebra (S.presheaf.stalk (q x)) (X.presheaf.stalk x) := (q.stalkMap x).hom.toAlgebra
  have hmap : Ideal.map (algebraMap (S.presheaf.stalk (q x)) (X.presheaf.stalk x))
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (q x))) = ⊥ := by
    rw [hmax, Ideal.map_bot]
  have e2 : X.presheaf.stalk x ≃+* (q.fiber (q x)).presheaf.stalk (q.asFiber x) := by
    exact (RingEquiv.quotientBot _).symm.trans ((Ideal.quotEquivOfEq hmap.symm).trans
      (Stacks.FiberCotangentIdentification.quotientEquivFiberStalkAt q x (q.asFiber x) rfl))
  have hF : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e2, ringKrullDim_stalk_eq_coheight]
    calc (Order.coheight (q.asFiber x) : WithBot ℕ∞) ≤ Order.krullDim (q.fiber (q x)) :=
          Order.coheight_le_krullDim _
      _ = topologicalKrullDim (q.fiber (q x)) := (topologicalKrullDim_eq_krullDim' _).symm
      _ ≤ 1 := hdim
  haveI := (hnorm x).1
  haveI := (hnorm x).2
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr hF
  haveI : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    have h := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)
    have h4 : IsIntegrallyClosed (X.presheaf.stalk x) ∧
        ∀ P : Ideal (X.presheaf.stalk x), P ≠ ⊥ → P.IsPrime →
          P = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
      refine ⟨inferInstance, fun P hP hPp => ?_⟩
      exact IsLocalRing.eq_maximalIdeal
        ((Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance P hP hPp))
    exact (h.out 4 1).mp h4
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv e2

theorem smoothAt_of_flat_generic {X S : Scheme.{u}} [IsIntegral S] (q : X ⟶ S)
    [LocallyOfFinitePresentation q] [IsLocallyNoetherian X] (x : X)
    (hx : q x = genericPoint S)
    (hnorm : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
    (hflat : (q.stalkMap x).hom.Flat) [PerfectField (S.residueField (q x))]
    (hdim : topologicalKrullDim (q.fiber (q x)) ≤ 1) :
    InfinitesimalLifting.SmoothAt q x := by
  refine Stacks.Tag01V9Closure.condition2_imp_condition1 q x ⟨hflat, ?_⟩
  have h := smoothAt_locus_eq_regular_locus (S.residueField (q x)) (q.fiberToSpecResidueField (q x))
  have hreg := isRegularLocalRing_fibre_stalk q x hx hnorm hdim
  have : q.asFiber x ∈ {z | InfinitesimalLifting.SmoothAt (q.fiberToSpecResidueField (q x)) z} := by
    rw [h]; exact hreg
  exact this

theorem flat_stalkMap_of_flat_resLE {X S : Scheme.{u}} (q : X ⟶ S) (U : S.Opens)
    (h : Flat (q.resLE U (q ⁻¹ᵁ U) le_rfl)) (x : X) (hx : x ∈ q ⁻¹ᵁ U) :
    (q.stalkMap x).hom.Flat := by
  have h1 : Flat ((q ⁻¹ᵁ U).ι ≫ q) := by
    rw [← Scheme.Hom.resLE_comp_ι q (le_refl (q ⁻¹ᵁ U))]
    infer_instance
  have h2 := (Flat.iff_flat_stalkMap _).mp h1 ⟨x, hx⟩
  have h3 := Scheme.Hom.stalkMap_comp (q ⁻¹ᵁ U).ι q ⟨x, hx⟩
  rw [h3] at h2
  haveI : IsOpenImmersion (q ⁻¹ᵁ U).ι := inferInstance
  haveI : IsIso ((q ⁻¹ᵁ U).ι.stalkMap ⟨x, hx⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (q ⁻¹ᵁ U).ι ⟨x, hx⟩
  have hb : Function.Bijective ((q ⁻¹ᵁ U).ι.stalkMap ⟨x, hx⟩).hom :=
    ConcreteCategory.bijective_of_isIso _
  have h4 : (((q ⁻¹ᵁ U).ι.stalkMap ⟨x, hx⟩).hom.comp (q.stalkMap ((q ⁻¹ᵁ U).ι ⟨x, hx⟩)).hom).Flat :=
    h2
  exact (RingHom.Flat.comp_iff_of_bijective_left hb).mp h4

theorem isPullback_comp_mono {A B C : Scheme.{u}} (f : A ⟶ B) (i : B ⟶ C) [Mono i] :
    IsPullback f (𝟙 A) i (f ≫ i) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => by simp)
    (fun s m h1 h2 => by simpa using h2)⟩⟩
  apply (cancel_mono i).1
  simpa using s.condition.symm

theorem of_comp_mono {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    {A B C : Scheme.{u}} (f : A ⟶ B) (i : B ⟶ C) [Mono i] (h : P (f ≫ i)) : P f :=
  MorphismProperty.of_isPullback (isPullback_comp_mono f i).flip h

theorem exists_smoothOfRelativeDimension_of_preirreducible {Y S : Scheme.{u}} (g : Y ⟶ S)
    [Smooth g] [IrreducibleSpace Y] : ∃ d : ℕ, SmoothOfRelativeDimension d g := by
  let : ∀ n, IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) := fun n =>
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} n)
  obtain ⟨x₀, -⟩ := (IrreducibleSpace.isIrreducible_univ (X := Y)).nonempty
  choose V hxV n hn using Smooth.exists_smoothOfRelativeDimension_nbhd g
  have key : ∀ x y, y ∈ V x → n y = n x := by
    intro x y hy
    let W : Y.Opens := V x ⊓ V y
    have hxW : ∀ z, W ≤ V z → SmoothOfRelativeDimension (n z) (W.ι ≫ g) := fun z hz => by
      rw [← Y.homOfLE_ι hz, Category.assoc]
      exact IsZariskiLocalAtSource.comp (hn z) _
    have h1 := hxW y inf_le_right
    have h2 := hxW x inf_le_left
    exact SmoothOfRelativeDimension.eq_of_mem (W.ι ≫ g) (n y) (n x) h2 ⟨y, hy, hxV y⟩
  have hloc : IsLocallyConstant n := IsLocallyConstant.iff_exists_open _ |>.2 fun y =>
    ⟨V y, (V y).2, hxV y, fun z hz => key y z hz⟩
  haveI : PreconnectedSpace Y := ⟨IsPreirreducible.isPreconnected (IrreducibleSpace.isIrreducible_univ (X := Y)).2⟩
  have hall : ∀ y, n y = n x₀ := fun y => hloc.apply_eq_of_preconnectedSpace y x₀
  have hcov : (⨆ x, V x) = ⊤ :=
    top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hxV y⟩
  refine ⟨n x₀, IsZariskiLocalAtSource.of_iSup_eq_top V hcov fun i => ?_⟩
  have := hn i
  rwa [hall i] at this

theorem isHomeomorph_fiberMapOfComp {Y X S : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (s : S) (h : f ⁻¹' {s} ⊆ Set.range j) :
    IsHomeomorph (Scheme.Hom.fiberMapOfComp j f s) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(Scheme.Hom.fiberMapOfComp j f s).isOpenEmbedding.isEmbedding, ?_⟩
  rw [← Set.range_eq_univ, Scheme.Hom.range_fiberMapOfComp]
  refine Set.eq_univ_of_forall fun z => ?_
  apply h
  rw [← Scheme.Hom.range_fiberι]
  exact ⟨z, rfl⟩

theorem smoothOfRelativeDimension_one_restrict {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (q : X ⟶ S) [LocallyOfFiniteType q] (V' : S.Opens)
    (hsm : ∀ x : X, q x ∈ V' → InfinitesimalLifting.SmoothAt q x)
    (hfib : topologicalKrullDim (q.fiber (genericPoint S)) = 1) :
    SmoothOfRelativeDimension 1 (q ∣_ V') := by
  by_cases hY : Nonempty (q ⁻¹ᵁ V')
  · obtain ⟨x0⟩ := hY
    have hη : genericPoint S ∈ V' := (genericPoint_specializes (q x0.1)).mem_open V'.2 x0.2
    haveI : Nonempty (q ⁻¹ᵁ V').toScheme := ⟨x0⟩
    haveI : IsIntegral (q ⁻¹ᵁ V').toScheme := isIntegral_of_isOpenImmersion (q ⁻¹ᵁ V').ι
    have hsmooth : Smooth ((q ⁻¹ᵁ V').ι ≫ q) :=
      (InfinitesimalLifting.smooth_iff_forall_smoothAt _).mpr fun z =>
        InfinitesimalLifting.SmoothAt.comp_isOpenImmersion _ q z (hsm _ z.2)
    haveI : IrreducibleSpace (q ⁻¹ᵁ V').toScheme := inferInstance
    obtain ⟨n, hn⟩ := exists_smoothOfRelativeDimension_of_preirreducible ((q ⁻¹ᵁ V').ι ≫ q)
    haveI := hn
    have hRD := SmoothOfRelativeDimension.relativeDimension n ((q ⁻¹ᵁ V').ι ≫ q)
    have hcond : q ⁻¹' {genericPoint S} ⊆ Set.range (q ⁻¹ᵁ V').ι := by
      intro x hx
      rw [Scheme.Opens.range_ι]
      change q x ∈ V'
      rw [show q x = genericPoint S from hx]
      exact hη
    have hhomeo := isHomeomorph_fiberMapOfComp (q ⁻¹ᵁ V').ι q (genericPoint S) hcond
    have hne : Nonempty (q.fiber (genericPoint S)) := by
      by_contra hcon
      have := (topologicalKrullDim_eq_bot_iff_isEmpty (q.fiber (genericPoint S))).mpr
        (not_nonempty_iff.mp hcon)
      rw [hfib] at this
      exact absurd this (by simp)
    obtain ⟨z⟩ := hne
    obtain ⟨w, -⟩ := hhomeo.surjective z
    have h1 := (hRD (genericPoint S) ⟨w⟩).2
    rw [IsHomeomorph.topologicalKrullDim_eq _ hhomeo, hfib] at h1
    have hn1 : n = 1 := by exact_mod_cast h1.symm
    subst hn1
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
    exact of_comp_mono (P := @SmoothOfRelativeDimension 1) (q ∣_ V') V'.ι
      (by rw [morphismRestrict_ι]; exact hn)
  · haveI : IsEmpty (q ⁻¹ᵁ V') := not_nonempty_iff.mp hY
    exact ⟨fun x => (IsEmpty.false x).elim⟩

theorem exists_smooth_open_general {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    [IsLocallyNoetherian S] (q : X ⟶ S) [IsProper q]
    [hperf : PerfectField (S.residueField (genericPoint S))]
    (hnorm : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z))
    (hfib : topologicalKrullDim (q.fiber (genericPoint S)) = 1)
    (U₀ : S.Opens) (hU₀ : Nonempty U₀) :
    ∃ V : S.Opens, genericPoint S ∈ V ∧ V ≤ U₀ ∧
      ∀ V' : S.Opens, V' ≤ V → SmoothOfRelativeDimension 1 (q ∣_ V') := by
  haveI : LocallyOfFiniteType q := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : LocallyOfFinitePresentation q := inferInstance
  obtain ⟨U₁, hd, hflat, -⟩ := exists_dense_open_flat_finitePresentation_structureSheaf q
  have hηU₁ : genericPoint S ∈ U₁ := by
    refine ((genericPoint_spec S).mem_open_set_iff U₁.2).mpr ?_
    obtain ⟨y, hy⟩ := hd.nonempty
    exact ⟨y, Set.mem_univ _, hy⟩
  have hηU₀ : genericPoint S ∈ U₀ := by
    obtain ⟨y⟩ := hU₀
    exact (genericPoint_specializes y.1).mem_open U₀.2 y.2
  have hZ : IsClosed {x : X | ¬ InfinitesimalLifting.SmoothAt q x} :=
    (isOpen_smoothAt_locus q).isClosed_compl
  have hT : IsClosed (q '' {x : X | ¬ InfinitesimalLifting.SmoothAt q x}) :=
    q.isClosedMap _ hZ
  have hηT : genericPoint S ∉ q '' {x : X | ¬ InfinitesimalLifting.SmoothAt q x} := by
    rintro ⟨z, hz, hzη⟩
    apply hz
    haveI : PerfectField (S.residueField (q z)) := by rw [hzη]; exact hperf
    refine smoothAt_of_flat_generic q z hzη hnorm ?_ ?_
    · exact flat_stalkMap_of_flat_resLE q U₁ hflat z (by
        change q z ∈ U₁
        rw [hzη]; exact hηU₁)
    · rw [hzη]; exact hfib.le
  refine ⟨⟨(q '' {x : X | ¬ InfinitesimalLifting.SmoothAt q x})ᶜ, hT.isOpen_compl⟩ ⊓ U₀,
    ⟨hηT, hηU₀⟩, inf_le_right, fun V' hV' => ?_⟩
  refine smoothOfRelativeDimension_one_restrict q V' (fun x hx => ?_) hfib
  by_contra hns
  exact (hV' hx).1 ⟨x, hns, rfl⟩

theorem charZero_residueField_generic {S : Scheme.{u}} [IsIntegral S] [CharZero S.functionField] :
    CharZero (S.residueField (genericPoint S)) := by
  have hfield : IsField (S.presheaf.stalk (genericPoint S)) :=
    isField_stalk_of_closure_mem_irreducibleComponents S _
      (by simp [irreducibleComponents_eq_singleton])
  have hmax := IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  let f : S.presheaf.stalk (genericPoint S) →+* S.residueField (genericPoint S) :=
    IsLocalRing.residue (S.presheaf.stalk (genericPoint S))
  refine charZero_of_injective_ringHom (f := f) ?_
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk (genericPoint S)) := by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
    exact ha
  rwa [hmax] at this

theorem exists_smooth_open_Pn {k : Type u} [Field k] [CharZero k] {m : ℕ}
    {X' : Scheme.{u}} [IsIntegral X']
    (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) [IsProper q]
    (hnorm : KLOS.LeanEvalDefs.IsNormalScheme X')
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1)
    (U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens) (hU₀ : Nonempty U₀) :
    ∃ V : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty V ∧ V ≤ U₀ ∧
      ∀ V' : (projectiveSpaceOver m (Spec (.of k))).Opens, V' ≤ V →
        SmoothOfRelativeDimension 1 (q ∣_ V') := by
  haveI : CharZero (projectiveSpaceOver m (Spec (.of k))).functionField :=
    KLOS.Neron.charZero_functionField_of_hom (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k))
  haveI := charZero_residueField_generic (S := projectiveSpaceOver m (Spec (.of k)))
  obtain ⟨V, hV, hVU, h⟩ := exists_smooth_open_general q hnorm hfib U₀ hU₀
  exact ⟨V, ⟨⟨_, hV⟩⟩, hVU, h⟩

end KLOS.Ji.SP
end
