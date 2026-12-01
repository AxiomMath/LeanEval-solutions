module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Spread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Incidence
public import StacksFrontier.AlgebraicGeometry.Flatness.SubschemeFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Basic

set_option maxSynthPendingDepth 3

/-!
# The universal family of tuples `Z(s₁) ∩ ⋯ ∩ Z(s_c)`

On `W = 𝔸(Fin c × basis; X)` the universal tuple of sections cuts out the closed subscheme
`𝒵 ⊆ W` (the sum of the pullbacks of the universal divisor along the `c` coordinate projections).
The family `𝒵 → 𝔸(Fin c × basis; Spec k)` is proper and of finite presentation, and its fibre
over the `k`-point attached to a tuple `s` is the scheme-theoretic intersection `⋂ Z(sᵢ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Tuple.Family

open KLOS.Lsim.Avoid KLOS.Bertini Stacks.Ample Stacks.Chow

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L] (V : LinSys f L) [FiniteDimensional k V] (c : ℕ)

/-- The constant family of `c` copies of `L`. -/
abbrev Lc : Fin c → X.Modules := fun _ => L

/-- The constant family of `c` copies of `V`. -/
abbrev Vc : ∀ i : Fin c, LinSys f (Lc L c i) := fun _ => V

/-- The universal tuple ideal sheaf on `𝔸(ι; X)`. -/
def UnivIdeal : (TotalSpace f (Lc L c) (Vc f L V c)).IdealSheafData :=
  Finset.univ.sup fun i : Fin c =>
    (familyOf f V).universalDivisor.comap (rho f (Lc L c) (Vc f L V c) i)

/-- The universal family of tuple intersections. -/
abbrev UnivScheme : Scheme.{u} := (UnivIdeal f L V c).subscheme

/-- The universal family over the parameter space. -/
def univMap : UnivScheme f L V c ⟶ ParamSpace f (Lc L c) (Vc f L V c) :=
  (UnivIdeal f L V c).subschemeι ≫ totalToParam f (Lc L c) (Vc f L V c)

instance isProper_univMap [IsProper f] : IsProper (univMap f L V c) := by
  unfold univMap
  haveI : IsProper (totalToParam f (Lc L c) (Vc f L V c)) := inferInstance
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
    LocallyOfFinitePresentation (totalToParam f (Lc L c) (Vc f L V c)) := by
  have h1 : LocallyOfFiniteType (totalToParam f (Lc L c) (Vc f L V c)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (AffineSpace.isPullback_map (n := Idx f (Lc L c) (Vc f L V c)) f).flip inferInstance
  haveI : IsLocallyNoetherian (ParamSpace f (Lc L c) (Vc f L V c)) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸(Idx f (Lc L c) (Vc f L V c); Spec (.of k)) ↘ Spec (.of k))
  infer_instance

theorem finitePresentation_univMap [IsProper f] : FinitePresentation (univMap f L V c) := by
  have h1 : FinitePresentation (UnivIdeal f L V c).subschemeι := by
    refine finitePresentation_subschemeι_finset_sup _ _ fun i _ => ?_
    refine finitePresentation_subschemeι_comap _ _ ?_
    rw [finitePresentation_subschemeι_iff_locally]
    haveI : LocallyOfFiniteType f := inferInstance
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : IsLocallyNoetherian (TotalSpace f (Lc L c) (Vc f L V c)) :=
      LocallyOfFiniteType.isLocallyNoetherian (𝔸(Idx f (Lc L c) (Vc f L V c); X) ↘ X)
    haveI : IsLocallyNoetherian (familyOf f V).parameterSpace :=
      LocallyOfFiniteType.isLocallyNoetherian (familyOf f V).parameterProjection
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := (familyOf f V).universalDivisor.subschemeι)).2
      inferInstance
  have h2 : LocallyOfFinitePresentation (totalToParam f (Lc L c) (Vc f L V c)) := inferInstance
  unfold univMap
  haveI := h1.1
  refine ⟨inferInstance, ?_, ?_⟩
  · have : QuasiCompact (totalToParam f (Lc L c) (Vc f L V c)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
        (AffineSpace.isPullback_map (n := Idx f (Lc L c) (Vc f L V c)) f).flip inferInstance
    infer_instance
  · have : QuasiSeparated (totalToParam f (Lc L c) (Vc f L V c)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
        (AffineSpace.isPullback_map (n := Idx f (Lc L c) (Vc f L V c)) f).flip inferInstance
    infer_instance

theorem comap_finset_sup {Y Z : Scheme.{u}} (g : Y ⟶ Z) {ι : Type*} (S : Finset ι)
    (I : ι → Z.IdealSheafData) :
    (S.sup I).comap g = S.sup fun i => (I i).comap g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sup_insert, ih]

/-- The `i`-th component: pulling the universal divisor back along `σ ≫ ρᵢ` gives `Z(sᵢ)`. -/
theorem comap_component (s : Fin c → V) (i : Fin c) :
    ((familyOf f V).universalDivisor.comap (rho f (Lc L c) (Vc f L V c) i)).comap
        (tupleSection f (Lc L c) (Vc f L V c) s) =
      zeroSchemeOfSection X L (sec (s i)) := by
  haveI := isIso_baseChangeToX_self f V
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  set bc := (familyOf f V).baseChangeToX k with hbc
  have h1 : bc ≫ tupleSection f (Lc L c) (Vc f L V c) s ≫ rho f (Lc L c) (Vc f L V c) i =
      (familyOf f V).fibreParameterMap k (coords (s i)) :=
    baseChangeToX_comp_tupleSection_rho f (Lc L c) (Vc f L V c) s i
  have h2 := (familyOf f V).specializedDivisor_eq_comap k (coords (s i))
  rw [← h1, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at h2
  have h3 : (familyOf f V).specializedDivisor k (coords (s i)) =
      (zeroSchemeOfSection X L (sec (s i))).comap bc := by
    unfold Stacks.Bertini.FamilyDivisors.specializedDivisor
    rw [specializedSection_coords]
    exact Stacks.Divisors.zeroScheme_pullback bc L (sec (s i))
  rw [h3] at h2
  have key : ∀ J : X.IdealSheafData, (J.comap bc).comap (inv bc) = J := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  refine Eq.symm ?_
  calc zeroSchemeOfSection X L (sec (s i)) = ((zeroSchemeOfSection X L (sec (s i))).comap bc).comap (inv bc) :=
        (key _).symm
    _ = (((((familyOf f V).universalDivisor.comap (rho f (Lc L c) (Vc f L V c) i)).comap
          (tupleSection f (Lc L c) (Vc f L V c) s)).comap bc)).comap (inv bc) := by rw [h2]
    _ = _ := key _

/-- The comap of the universal tuple ideal along the section attached to a tuple `s` is the
tuple ideal. -/
theorem comap_tupleSection_univIdeal (s : Fin c → V) :
    (UnivIdeal f L V c).comap (tupleSection f (Lc L c) (Vc f L V c) s) =
      tupleIdeal L (fun i => sec (s i)) := by
  unfold UnivIdeal tupleIdeal
  rw [comap_finset_sup]
  exact Finset.sup_congr rfl fun i _ => comap_component f L V c s i

theorem isPullback_univMap (s : Fin c → V) :
    ∃ i : (tupleIdeal L (fun j => sec (s j))).subscheme ⟶ UnivScheme f L V c,
      IsPullback i ((tupleIdeal L (fun j => sec (s j))).subschemeι ≫ f) (univMap f L V c)
        (tuplePoint f (Lc L c) (Vc f L V c) s) := by
  have key : ∀ J : X.IdealSheafData,
      (UnivIdeal f L V c).comap (tupleSection f (Lc L c) (Vc f L V c) s) = J →
      ∃ i : J.subscheme ⟶ UnivScheme f L V c,
        IsPullback i (J.subschemeι ≫ f) (univMap f L V c) (tuplePoint f (Lc L c) (Vc f L V c) s) := by
    intro J hJ
    subst hJ
    exact ⟨_, (isPullback_comap _ _).paste_vert (isPullback_tupleSection f (Lc L c) (Vc f L V c) s)⟩
  exact key _ (comap_tupleSection_univIdeal f L V c s)

end KLOS.Bertini.Tuple.Family

end
