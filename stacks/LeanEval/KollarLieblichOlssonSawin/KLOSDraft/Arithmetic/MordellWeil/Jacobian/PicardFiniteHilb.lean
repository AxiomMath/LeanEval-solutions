module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardFiniteBasic
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurve
public import StacksFrontier.AlgebraicGeometry.Picard.DegreeAtLeastGenus
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapFibreEuler
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
public import StacksFrontier.AlgebraicGeometry.Picard.RelativeCurveDegreeBaseChange
public import StacksFrontier.AlgebraicGeometry.TwoAffineCech.OverScheme
public import StacksFrontier.AlgebraicGeometry.TwoAffineCech.CurveCover
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFamilyPicardClass
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.DegreeOneFromPoints
public import StacksFrontier.AlgebraicGeometry.Curves.BaseChangeTwistInputs

set_option maxSynthPendingDepth 3

/-!
# Universal degree-`g` class on the Hilbert scheme and its pullbacks
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardCurve

universe u

namespace KLOS.MordellWeil.Jacobian.PicFin

section Hilb

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsCurve k f] [Smooth f] (H : Over (Spec (.of k)))
  (hH : Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H (genus f))

/-- The class of `𝒪(D)` for the universal family `D` over the Hilbert scheme. -/
def univClass : Stacks.Picard.ofScheme ((Over.pullback H.hom).obj (Over.mk f)).left :=
  haveI : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  (hH.family (𝟙 H)).picardClass

theorem schemePullbackClass_univClass {T : Over (Spec (.of k))} (b : T ⟶ H) :
    Stacks.Picard.schemePullbackClass (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b)
        (univClass f H hH) =
      haveI : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
        smoothOfRelativeDimension_one_of_isCurve k f
      (hH.family b).picardClass := by
  haveI : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  exact Stacks.Hilbert.HilbertFamily.schemePullbackClass_picardClass _ _ _
    (by simpa using hH.naturality b (𝟙 H))

instance isProper_univSnd : IsProper ((Over.pullback H.hom).obj (Over.mk f)).hom :=
  inferInstanceAs (IsProper (pullback.snd f H.hom))

section KPoint

variable {K : Type u} [Field K] [Algebra k K]

local notation3 "𝔞" => Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- Cohomology dimensions of the pullback of a class along a `K`-point of the Hilbert scheme are
the fibre ranks at the image point. -/
theorem crank_pullback_univ (b : Over.mk 𝔞 ⟶ H)
    (w : Stacks.Picard.ofScheme ((Over.pullback H.hom).obj (Over.mk f)).left)
    (s : Spec (.of K)) (n : ℕ) :
    crank (pullback.snd f 𝔞)
      (Stacks.Picard.schemePullbackClass (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b) w) n =
    classFibreRank ((Over.pullback H.hom).obj (Over.mk f)).hom w (b.left s) n := by
  have hq := Stacks.Hilbert.isPullback_familyBaseChangeMap (Over.mk f) b
  rw [crank_eq_classFibreRank _ _ s]
  exact classFibreRank_schemePullbackClass _ _ _ b.left hq w s n

/-- **Abel surjectivity in degree `g`**: every class of degree `g` on `X_K` is the pullback of the
universal class along a `K`-point of the Hilbert scheme. -/
theorem exists_point_univClass_eq [GeometricallyIrreducible f]
    (c : Stacks.Picard.ofScheme (pullback f 𝔞))
    (hc : invertibleCurveDegreeHom K (pullback.snd f 𝔞)
      (topologicalKrullDim_pullback_le_one k K f) c = genus f) :
    ∃ b : Over.mk 𝔞 ⟶ H,
      Stacks.Picard.schemePullbackClass (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b)
        (univClass f H hH) = c := by
  haveI : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  have hZ : IsPullback (pullback.fst f 𝔞) (pullback.snd f 𝔞) f 𝔞 := IsPullback.of_hasPullback f 𝔞
  have := Stacks.AbelMap.isProper_of_isPullback f _ _ hZ
  have := Stacks.AbelMap.isIntegral_of_isPullback f _ _ hZ
  have := Stacks.AbelMap.isIso_globalSections_of_isPullback f _ _ hZ
  have hdim := topologicalKrullDim_pullback_le_one k K f
  have hgen : genus (pullback.snd f 𝔞) = genus f :=
    genus_baseChange k K _ _ f hZ
  have hLinv := (Stacks.Picard.picardRepresentative (pullback f 𝔞).toRingedSpace c).property
  have : SheafOfModules.IsInvertible (pullback f 𝔞).presheaf (pullback f 𝔞).ringCatSheaf.2
      (Stacks.Picard.picardRepresentative (pullback f 𝔞).toRingedSpace c).obj := hLinv
  obtain ⟨D, d, hD, ⟨e⟩, hflf, hd'⟩ :=
    exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree K (pullback.snd f 𝔞) hdim
      (Stacks.Picard.picardRepresentative (pullback f 𝔞).toRingedSpace c).obj
      (by rw [hgen]; exact (le_of_eq hc.symm))
  have hdeg : (d : ℤ) = genus f := hd'.trans hc
  obtain rfl : d = genus f := by exact_mod_cast hdeg
  let Dfam : Stacks.Hilbert.HilbertFamily (Over.mk f) (Over.mk 𝔞) (genus f) := ⟨D, hflf⟩
  refine ⟨(hH.family).symm Dfam, ?_⟩
  rw [schemePullbackClass_univClass f H hH, Equiv.apply_symm_apply,
    Stacks.Hilbert.HilbertFamily.picardClass_eq _ hD]
  conv_rhs => rw [← Stacks.Picard.classOf_picardRepresentative (pullback f 𝔞).toRingedSpace c]
  exact ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩)

end KPoint

end Hilb

section Cover

variable (k : Type u) [Field k] [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [IsCurve k f] [Smooth f]

/-- The projection from the universal curve over the Hilbert scheme to the curve. -/
abbrev pH (H : Over (Spec (.of k))) : ((Over.pullback H.hom).obj (Over.mk f)).left ⟶ X :=
  pullback.fst f H.hom

/-- The locus of the Hilbert scheme where the universal class twisted by `y` is normalized. -/
def normLocus (H : Over (Spec (.of k)))
    (hH : Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H (genus f))
    (y : Stacks.Picard.ofScheme X) : Set H.left :=
  {t | classFibreRank ((Over.pullback H.hom).obj (Over.mk f)).hom
        (univClass f H hH + Stacks.Picard.schemePullbackClass (pH k f H) y) t 1 = 0 ∧
      classFibreRank ((Over.pullback H.hom).obj (Over.mk f)).hom
        (univClass f H hH + Stacks.Picard.schemePullbackClass (pH k f H) y) t 0 = 1}

theorem isOpen_normLocus (H : Over (Spec (.of k)))
    (hH : Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H (genus f))
    (y : Stacks.Picard.ofScheme X) : IsOpen (normLocus k f H hH y) := by
  have hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  have : AlgebraicGeometry.IsNoetherian X :=
    Stacks.HQuasiProjectiveDimensionOne.isNoetherian_of_finiteType_over_field f
  have : X.IsSeparated := Stacks.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field f
  obtain ⟨U, hU, hUaff⟩ := Stacks.TwoAffineCech.exists_cover_isAffineOpen X hdim
  exact Stacks.TwoAffineCech.isOpen_setOf_fibreCohomology_of_isPullback f U hU hUaff H.hom
    (pH k f H) (pullback.snd f H.hom) (IsPullback.of_hasPullback f H.hom)
    (rep (univClass f H hH + Stacks.Picard.schemePullbackClass (pH k f H) y)) 1

theorem exists_mem_normLocus (H : Over (Spec (.of k)))
    (hH : Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H (genus f))
    (t : H.left) : ∃ y, t ∈ normLocus k f H hH y := by
  letI := Stacks.AbelMap.residueFieldAlgebra (T := H) t
  let b : Stacks.AbelMap.residueFieldPoint t ⟶ H := Stacks.AbelMap.residueFieldPointι t
  let K := H.left.residueField t
  let ct : Stacks.Picard.ofScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    Stacks.Picard.schemePullbackClass
    (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b) (univClass f H hH)
  obtain ⟨c₀, h0, h1⟩ :=
    exists_finrank_cohomologyOverField_add_schemePullbackClass_eq_one k K f ct
  refine ⟨c₀, ?_⟩
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hs : b.left s = t := Scheme.fromSpecResidueField_apply t s
  have hcomp : Stacks.Picard.schemePullbackClass
      (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b)
      (Stacks.Picard.schemePullbackClass (pH k f H) c₀) =
      Stacks.Picard.schemePullbackClass (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))) c₀ := by
    rw [Stacks.Picard.schemePullbackClass_comp]
    congr 1
    exact Stacks.Hilbert.familyBaseChangeMap_comp_fst _ _
  have key : ∀ n, crank (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (ct + Stacks.Picard.schemePullbackClass (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))) c₀) n =
      classFibreRank ((Over.pullback H.hom).obj (Over.mk f)).hom
        (univClass f H hH + Stacks.Picard.schemePullbackClass (pH k f H) c₀) t n := by
    intro n
    rw [← hcomp, ← Stacks.Picard.schemePullbackClass_add, crank_pullback_univ f H b _ s n, hs]
  refine ⟨?_, ?_⟩
  · rw [← key 1]
    exact PicFin.finrank_eq_zero_of_isZero h1
  · rw [← key 0]
    exact h0

/-- **Compactness of the Hilbert scheme**: finitely many twists suffice to normalize every class
of degree `g`. -/
theorem exists_finite_cover :
    ∃ S : Finset (Stacks.Picard.ofScheme X),
      ∀ (K : Type u) [Field K] [Algebra k K]
        (c : Stacks.Picard.ofScheme
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
        invertibleCurveDegreeHom K
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
          (topologicalKrullDim_pullback_le_one k K f) c = genus f →
        ∃ y ∈ S, IsNorm (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
          (c + Stacks.Picard.schemePullbackClass
            (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y) := by
  have : IrreducibleSpace X := inferInstance
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  obtain ⟨⟨H, hH⟩⟩ := Stacks.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve k f (genus f)
  have : IsProper H.hom := (Stacks.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k f _ H hH).2
  have : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y => normLocus k f H hH y)
    (isOpen_normLocus k f H hH) (fun t _ => by
      obtain ⟨y, hy⟩ := exists_mem_normLocus k f H hH t
      exact Set.mem_iUnion.2 ⟨y, hy⟩)
  refine ⟨F, ?_⟩
  intro K _ _ c hc
  obtain ⟨b, hb⟩ := exists_point_univClass_eq f H hH c hc
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hmem := hF (Set.mem_univ (b.left s))
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨y, hyF, hy⟩ := hmem
  refine ⟨y, hyF, ?_⟩
  have hcomp : Stacks.Picard.schemePullbackClass
      (Stacks.Hilbert.familyBaseChangeMap (Over.mk f) b)
      (Stacks.Picard.schemePullbackClass (pH k f H) y) =
      Stacks.Picard.schemePullbackClass (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y := by
    rw [Stacks.Picard.schemePullbackClass_comp]
    congr 1
    exact Stacks.Hilbert.familyBaseChangeMap_comp_fst _ _
  have key : ∀ n, crank (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (c + Stacks.Picard.schemePullbackClass (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y) n =
      classFibreRank ((Over.pullback H.hom).obj (Over.mk f)).hom
        (univClass f H hH + Stacks.Picard.schemePullbackClass (pH k f H) y) (b.left s) n := by
    intro n
    rw [← hcomp, ← hb, ← Stacks.Picard.schemePullbackClass_add, crank_pullback_univ f H b _ s n]
  exact ⟨by rw [key]; exact hy.1, by rw [key]; exact hy.2⟩


/-- **A class of degree one**: a rational point of a smooth curve over a separably closed field. -/
theorem exists_class_degree_one :
    ∃ z : Stacks.Picard.ofScheme X, invertibleCurveDegreeHom k f
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le z = 1 := by
  have hp : IsPullback (𝟙 X) f f (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    have : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
      rw [← Spec.map_id]; rfl
    rw [this]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨x₀, hx₀, hiso, hC, -⟩ := exists_rationalPoint_mem k k f f (𝟙 X) hp Set.univ
    isOpen_univ (by
      have : Nonempty X := inferInstance
      exact Set.univ_nonempty)
  have hdim := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  set D := Scheme.IdealSheafData.vanishingIdeal (⟨{x₀}, hx₀⟩ : TopologicalSpace.Closeds X) with hD
  refine ⟨Stacks.Divisors.picardClass D, ?_⟩
  rw [invertibleCurveDegreeHom_picardClass k f hdim _
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard D)]
  have h := invertibleCurveDegree_modulesInvertibleSheaf_vanishingIdeal_singleton f hdim hx₀
  refine h.trans ?_
  -- the residue field is `k`
  let φ : CommRingCat.of k ⟶ X.residueField x₀ :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x₀
  have hφ : Spec.map φ = X.fromSpecResidueField x₀ ≫ f := by
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecResidueField_toSpecΓ, Category.assoc,
      Category.assoc, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have hSpec : IsIso (Spec.map φ) := hφ ▸ hiso
  have : IsIso (Scheme.Spec.map φ.op) := hSpec
  have : IsIso φ.op := isIso_of_reflects_iso φ.op Scheme.Spec
  have : IsIso φ := isIso_of_op φ
  have hbij : Function.Bijective φ := (ConcreteCategory.isIso_iff_bijective φ).mp this
  letI : Algebra k (X.residueField x₀) := φ.hom.toAlgebra
  let e : k ≃ₐ[k] X.residueField x₀ := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
  exact_mod_cast e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)


/-- **Finitely many twists normalize every class** (over a separably closed field): there are a
finite set `S` of classes on `X` and a class `z` of degree one such that every class `c` on every
base change `X_K` becomes normalized after adding the pullback of `y + m • z` for some `y ∈ S`
and `m ∈ ℤ`. -/
theorem exists_finite_twist_family :
    ∃ (S : Finset (Stacks.Picard.ofScheme X)) (z : Stacks.Picard.ofScheme X),
      ∀ (K : Type u) [Field K] [Algebra k K]
        (c : Stacks.Picard.ofScheme
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
        ∃ (m : ℤ), ∃ y ∈ S,
          IsNorm (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
            (c + Stacks.Picard.schemePullbackClass
              (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (y + m • z)) := by
  obtain ⟨S, hS⟩ := exists_finite_cover k f
  obtain ⟨z, hz⟩ := exists_class_degree_one k f
  refine ⟨S, z, ?_⟩
  intro K _ _ c
  have hdim := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
  have hdimK := topologicalKrullDim_pullback_le_one k K f
  have hpb := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  set 𝔭 := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  set 𝔣 := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  set m : ℤ := (genus f : ℤ) - invertibleCurveDegreeHom K 𝔣 hdimK c with hm
  have hdeg : invertibleCurveDegreeHom K 𝔣 hdimK
      (c + Stacks.Picard.schemePullbackClass 𝔭 (m • z)) = genus f := by
    have h1 : Stacks.Picard.schemePullbackClass 𝔭 (m • z) =
        (Stacks.Picard.schemePullbackClassHom 𝔭) (m • z) := rfl
    rw [h1, map_add, map_zsmul, map_zsmul]
    have h2 := invertibleCurveDegreeHom_schemePullbackClass_of_isPullback k K hpb hdim hdimK z
    have h3 : invertibleCurveDegreeHom K 𝔣 hdimK
        ((Stacks.Picard.schemePullbackClassHom 𝔭) z) = 1 := h2.trans hz
    rw [h3]
    simp [hm]
  obtain ⟨y, hyS, hy⟩ := hS K _ hdeg
  refine ⟨m, y, hyS, ?_⟩
  have : c + Stacks.Picard.schemePullbackClass 𝔭 (y + m • z) =
      c + Stacks.Picard.schemePullbackClass 𝔭 (m • z) + Stacks.Picard.schemePullbackClass 𝔭 y := by
    rw [Stacks.Picard.schemePullbackClass_add, add_assoc,
      add_comm (Stacks.Picard.schemePullbackClass 𝔭 y)]
  rw [this]
  exact hy

end Cover

end KLOS.MordellWeil.Jacobian.PicFin

end
