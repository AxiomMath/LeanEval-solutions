module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Spread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Incidence
public import StacksFrontier.AlgebraicGeometry.Flatness.SubschemeFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.IrreducibleComponents

set_option maxSynthPendingDepth 3

/-!
# Spreading out for tuples with *varying* line bundles (`isGeneral_tuple_of_dense_mixed`)

Generalisation of `Bertini/Tuple/Family/{Univ,Dict,Main}.lean` from the constant family
`L, ..., L` to a family `L i`, `V i ⊆ Γ(X, L i)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Lsim.Dense.GeomIrred.Mixed

open KLOS.Lsim.Avoid KLOS.Bertini Stacks.Ample Stacks.Chow KLOS.Bertini.Tuple

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {c : ℕ}
  (L : Fin c → X.Modules) [∀ i, IsInvertibleModule X (L i)]
  (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)]

/-- The ideal sheaf of `⋂ Z(sᵢ)` for sections of different line bundles. -/
def tupleIdealD (L : Fin c → X.Modules) (s : ∀ i, Γ(L i, ⊤)) : X.IdealSheafData :=
  Finset.univ.sup fun i => zeroSchemeOfSection X (L i) (s i)

theorem support_tupleIdealD (L : Fin c → X.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    ((tupleIdealD L s).support : Set X) = ⋂ i, zeroLocus (L i) (s i) := by
  classical
  have : ∀ S : Finset (Fin c), ((S.sup fun i => zeroSchemeOfSection X (L i) (s i)).support : Set X) =
      ⋂ i ∈ S, zeroLocus (L i) (s i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sup_insert, Scheme.IdealSheafData.support_sup]
      have ih' := Set.ext_iff.1 ih
      ext x
      simp only [TopologicalSpace.Closeds.coe_inf, Set.mem_inter_iff, Set.mem_iInter] at ih' ⊢
      rw [Finset.forall_mem_insert]
      exact and_congr Iff.rfl (ih' x)
  simpa [tupleIdealD] using this Finset.univ

/-- The universal tuple ideal sheaf on `𝔸(ι; X)`. -/
def UnivIdeal : (TotalSpace f L V).IdealSheafData :=
  Finset.univ.sup fun i : Fin c =>
    (familyOf f (V i)).universalDivisor.comap (rho f L V i)

/-- The universal family of tuple intersections. -/
abbrev UnivScheme : Scheme.{u} := (UnivIdeal f L V).subscheme

/-- The universal family over the parameter space. -/
def univMap : UnivScheme f L V ⟶ ParamSpace f L V :=
  (UnivIdeal f L V).subschemeι ≫ totalToParam f L V

instance isProper_univMap [IsProper f] : IsProper (univMap f L V) := by
  unfold univMap
  haveI : IsProper (totalToParam f L V) := inferInstance
  infer_instance

theorem isPullback_comap {Y Z : Scheme.{u}} (I : Z.IdealSheafData) (σ : Y ⟶ Z) :
    IsPullback (Scheme.IdealSheafData.subschemeMap (I.comap σ) I σ (I.le_map_comap σ))
      (I.comap σ).subschemeι I.subschemeι σ :=
  (IsPullback.of_iso_pullback (P := (I.comap σ).subscheme) ⟨by simp [Scheme.IdealSheafData.subschemeMap_subschemeι]⟩
    (I.comapIso σ) (by simp) (by simp)).flip

theorem finitePresentation_subschemeι_finset_sup {Z : Scheme.{u}} {ι : Type*} (S : Finset ι)
    (I : ι → Z.IdealSheafData) (h : ∀ i ∈ S, FinitePresentation (I i).subschemeι) :
    FinitePresentation (S.sup I).subschemeι := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact Stacks.Flatness.finitePresentation_subschemeι_bot
  | insert a S ha ih =>
    rw [Finset.sup_insert]
    exact Stacks.Flatness.finitePresentation_subschemeι_sup (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem finitePresentation_subschemeι_iff_locally {Z : Scheme.{u}} (I : Z.IdealSheafData) :
    FinitePresentation I.subschemeι ↔ LocallyOfFinitePresentation I.subschemeι :=
  ⟨fun h => h.1, fun h => ⟨h, inferInstance, inferInstance⟩⟩

theorem finitePresentation_subschemeι_comap {Y Z : Scheme.{u}} (I : Z.IdealSheafData) (σ : Y ⟶ Z)
    (h : FinitePresentation I.subschemeι) : FinitePresentation (I.comap σ).subschemeι := by
  rw [finitePresentation_subschemeι_iff_locally] at h ⊢
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation)
    (isPullback_comap I σ) h

instance locallyOfFinitePresentation_totalToParam [IsProper f] :
    LocallyOfFinitePresentation (totalToParam f L V) := by
  have h1 : LocallyOfFiniteType (totalToParam f L V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (AffineSpace.isPullback_map (n := Idx f L V) f).flip inferInstance
  haveI : IsLocallyNoetherian (ParamSpace f L V) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k))
  infer_instance

theorem finitePresentation_univMap [IsProper f] : FinitePresentation (univMap f L V) := by
  have h1 : FinitePresentation (UnivIdeal f L V).subschemeι := by
    refine finitePresentation_subschemeι_finset_sup _ _ fun i _ => ?_
    refine finitePresentation_subschemeι_comap _ _ ?_
    rw [finitePresentation_subschemeι_iff_locally]
    haveI : LocallyOfFiniteType f := inferInstance
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : IsLocallyNoetherian (TotalSpace f L V) :=
      LocallyOfFiniteType.isLocallyNoetherian (𝔸(Idx f L V; X) ↘ X)
    haveI : IsLocallyNoetherian (familyOf f (V i)).parameterSpace :=
      LocallyOfFiniteType.isLocallyNoetherian (familyOf f (V i)).parameterProjection
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := (familyOf f (V i)).universalDivisor.subschemeι)).2
      inferInstance
  have h2 : LocallyOfFinitePresentation (totalToParam f L V) := inferInstance
  unfold univMap
  haveI := h1.1
  refine ⟨inferInstance, ?_, ?_⟩
  · have : QuasiCompact (totalToParam f L V) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
        (AffineSpace.isPullback_map (n := Idx f L V) f).flip inferInstance
    infer_instance
  · have : QuasiSeparated (totalToParam f L V) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
        (AffineSpace.isPullback_map (n := Idx f L V) f).flip inferInstance
    infer_instance

theorem comap_finset_sup {Y Z : Scheme.{u}} (g : Y ⟶ Z) {ι : Type*} (S : Finset ι)
    (I : ι → Z.IdealSheafData) :
    (S.sup I).comap g = S.sup fun i => (I i).comap g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sup_insert, ih]

/-- The `i`-th component: pulling the universal divisor back along `σ ≫ ρᵢ` gives `Z(sᵢ)`. -/
theorem comap_component (s : ∀ i, V i) (i : Fin c) :
    ((familyOf f (V i)).universalDivisor.comap (rho f L V i)).comap
        (tupleSection f L V s) =
      zeroSchemeOfSection X (L i) (sec (s i)) := by
  haveI := isIso_baseChangeToX_self f (V i)
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (L i) :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i))
  set bc := (familyOf f (V i)).baseChangeToX k with hbc
  have h1 : bc ≫ tupleSection f L V s ≫ rho f L V i =
      (familyOf f (V i)).fibreParameterMap k (coords (s i)) :=
    baseChangeToX_comp_tupleSection_rho f L V s i
  have h2 := (familyOf f (V i)).specializedDivisor_eq_comap k (coords (s i))
  rw [← h1, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at h2
  have h3 : (familyOf f (V i)).specializedDivisor k (coords (s i)) =
      (zeroSchemeOfSection X (L i) (sec (s i))).comap bc := by
    unfold Stacks.Bertini.FamilyDivisors.specializedDivisor
    rw [specializedSection_coords]
    exact Stacks.Divisors.zeroScheme_pullback bc (L i) (sec (s i))
  rw [h3] at h2
  have key : ∀ J : X.IdealSheafData, (J.comap bc).comap (inv bc) = J := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  refine Eq.symm ?_
  calc zeroSchemeOfSection X (L i) (sec (s i)) = ((zeroSchemeOfSection X (L i) (sec (s i))).comap bc).comap (inv bc) :=
        (key _).symm
    _ = (((((familyOf f (V i)).universalDivisor.comap (rho f L V i)).comap
          (tupleSection f L V s)).comap bc)).comap (inv bc) := by rw [h2]
    _ = _ := key _

/-- The comap of the universal tuple ideal along the section attached to a tuple `s` is the
tuple ideal. -/
theorem comap_tupleSection_univIdeal (s : ∀ i, V i) :
    (UnivIdeal f L V).comap (tupleSection f L V s) =
      tupleIdealD L (fun i => sec (s i)) := by
  unfold UnivIdeal tupleIdealD
  rw [comap_finset_sup]
  exact Finset.sup_congr rfl fun i _ => comap_component f L V s i

theorem isPullback_univMap (s : ∀ i, V i) :
    ∃ i : (tupleIdealD L (fun j => sec (s j))).subscheme ⟶ UnivScheme f L V,
      IsPullback i ((tupleIdealD L (fun j => sec (s j))).subschemeι ≫ f) (univMap f L V)
        (tuplePoint f L V s) := by
  have key : ∀ J : X.IdealSheafData,
      (UnivIdeal f L V).comap (tupleSection f L V s) = J →
      ∃ i : J.subscheme ⟶ UnivScheme f L V,
        IsPullback i (J.subschemeι ≫ f) (univMap f L V) (tuplePoint f L V s) := by
    intro J hJ
    subst hJ
    exact ⟨_, (isPullback_comap _ _).paste_vert (isPullback_tupleSection f L V s)⟩
  exact key _ (comap_tupleSection_univIdeal f L V s)


theorem fiberDimension_toSpec {k : Type u} [Field k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    (p : Spec (.of k)) : g.fiberDimension p = topologicalKrullDim Z := by
  unfold Scheme.Hom.fiberDimension
  rw [(g.fiberHomeo p).isHomeomorph.topologicalKrullDim_eq]
  have : g ⁻¹' {p} = Set.univ := by
    ext z; simp [Subsingleton.elim (g z) p]
  rw [show topologicalKrullDim (g ⁻¹' {p} : Set Z) = topologicalKrullDim Z from ?_]
  rw [this]
  exact (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq

theorem fiberDimension_univMap [IsProper f] (s : ∀ i, V i) (p : Spec (.of k)) :
    (univMap f L V).fiberDimension (tuplePoint f L V s p) =
      topologicalKrullDim (((tupleIdealD L (fun i => sec (s i))).support : Set X)) := by
  obtain ⟨i, hi⟩ := isPullback_univMap f L V s
  haveI := (finitePresentation_univMap f L V).1
  haveI : LocallyOfFiniteType (univMap f L V) := inferInstance
  have h1 := Scheme.Hom.fiberDimension_eq_of_isPullback hi
  have h2 := congrFun h1 p
  simp only [Function.comp_apply] at h2
  rw [← h2, fiberDimension_toSpec]
  set J := tupleIdealD L (fun i => sec (s i))
  rw [(J.subschemeι.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq]
  rw [Scheme.IdealSheafData.range_subschemeι]

theorem geometricallyIrreducible_fiber_iff [IsProper f] (s : ∀ i, V i) (p : Spec (.of k)) :
    GeometricallyIrreducible ((univMap f L V).fiberToSpecResidueField
        (tuplePoint f L V s p)) ↔
      GI f (tupleIdealD L (fun i => sec (s i))) := by
  obtain ⟨i, hi⟩ := isPullback_univMap f L V s
  have h1 := geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback _ _ _ _ hi
  have h2 : p ∈ {y' | GeometricallyIrreducible
      (((tupleIdealD L (fun i => sec (s i))).subschemeι ≫ f).fiberToSpecResidueField y')} ↔
      tuplePoint f L V s p ∈ {y | GeometricallyIrreducible
        ((univMap f L V).fiberToSpecResidueField y)} := by
    rw [h1]; rfl
  refine h2.symm.trans ?_
  have e : GeometricallyIrreducible ((tupleIdealD L (fun i => sec (s i))).subschemeι ≫ f) ↔
      GeometricallyIrreducible
        (((tupleIdealD L (fun i => sec (s i))).subschemeι ≫ f).fiberToSpecResidueField p) :=
    (GeometricallyIrreducible.iff_geometricallyIrreducible_fiber
      (f := (tupleIdealD L (fun i => sec (s i))).subschemeι ≫ f)).trans
      ⟨fun H => H p, fun H q => by rwa [Subsingleton.elim q p]⟩
  exact e.symm


/-- The coordinate basis of the tuple space indexed by the parameter index set. -/
def tupleBasis : Module.Basis (Idx f L V) k (∀ i, V i) :=
  (Pi.basis fun i : Fin c => Module.finBasis k (V i)).reindex
    (Equiv.sigmaCongrRight fun _ => Equiv.ulift.symm)

theorem tupleBasis_repr (s : ∀ i, V i) (j : Idx f L V) :
    (tupleBasis f L V).repr s j = tupleCoords f L V s j := by
  obtain ⟨i, ⟨t⟩⟩ := j
  simp [tupleBasis, tupleCoords, coords, Pi.basis_repr]
  rfl


theorem tupleBasis_repr_fun (s : ∀ i, V i) :
    ⇑((tupleBasis f L V).repr s) = tupleCoords f L V s :=
  funext (tupleBasis_repr f L V s)

theorem tupleCoords_surjective (a : Idx f L V → k) :
    ∃ s : ∀ i, V i, tupleCoords f L V s = a := by
  refine ⟨(tupleBasis f L V).repr.symm (Finsupp.equivFunOnFinite.symm a), ?_⟩
  funext j
  rw [← tupleBasis_repr]
  simp

/-- **Spreading out for tuples** (tuple version of `isGeneral_irreducible_of_dense`). -/
theorem isGeneral_tuple_of_dense' [Infinite k] [IsProper f] (d : ℕ)
    (hdense : ∀ φ : (∀ i, V i) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) →
      ∃ s : ∀ i, V i, φ s ≠ 0 ∧ GI f (tupleIdealD L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus (L i) (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := ∀ i, V i) (fun s =>
      GI f (tupleIdealD L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus (L i) (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) := by
  classical
  have hfp := finitePresentation_univMap f L V
  -- the dictionary for a tuple
  have dict : ∀ (s : ∀ i, V i) (p : Spec (.of k)),
      (GeometricallyIrreducible ((univMap f L V).fiberToSpecResidueField
          (ratPoint (tupleCoords f L V s) p)) ∧
        (univMap f L V).fiberDimension (ratPoint (tupleCoords f L V s) p) ≤
          (d : WithBot ℕ∞)) ↔
      (GI f (tupleIdealD L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus (L i) (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) := by
    intro s p
    have e : ratPoint (tupleCoords f L V s) p =
        tuplePoint f L V s p := rfl
    rw [e, geometricallyIrreducible_fiber_iff, fiberDimension_univMap,
      support_tupleIdealD]
  have hex : ∀ P : MvPolynomial (Idx f L V) k, P ≠ 0 →
      ∃ a, MvPolynomial.eval a P ≠ 0 := by
    intro P hP
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun a => by simpa using h a)
  obtain ⟨F, hF0, hF⟩ := Spread.exists_poly_of_dense (univMap f L V) hfp d (by
    intro P hP
    obtain ⟨a0, ha0⟩ := hex P hP
    obtain ⟨s0, hs0⟩ := tupleCoords_surjective f L V a0
    have hpoly : IsPolyFn (k := k) (fun s : ∀ i, V i =>
        MvPolynomial.eval (tupleCoords f L V s) P) := by
      obtain ⟨G, -, hG⟩ := exists_poly_of_basis (Module.finBasis k (∀ i, V i))
        (tupleBasis f L V) P hP
      refine ⟨G, fun s => ?_⟩
      have := hG s
      rw [tupleBasis_repr_fun] at this
      exact this.symm
    obtain ⟨s, hs, hgood⟩ := hdense _ hpoly ⟨s0, by simpa [hs0] using ha0⟩
    exact ⟨tupleCoords f L V s, hs, fun p => (dict s p).2 hgood⟩)
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k (∀ i, V i))
    (tupleBasis f L V) F hF0
  refine ⟨G, hG0, fun s hs => ?_⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  refine (dict s p).1 (hF _ ?_ p)
  have := hG s
  rw [tupleBasis_repr_fun] at this
  rw [← this]
  exact hs


end KLOS.Lsim.Dense.GeomIrred.Mixed

end
