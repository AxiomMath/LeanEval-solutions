module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLineCriterion.ProjectiveLineProperties
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeomSpec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeomCurve

set_option maxSynthPendingDepth 3

/-!
# C1, scheme side: from a prime of dimension `≤ 1` to a smooth projective curve

See `blueprint/B-AV-curveconnect.md` (node A).  Defines `ptEval` (the evaluation `R →+* k` of a
`k`-point of `Spec R`) and `CurveJoined`, and shows: two `k`-points whose kernels contain a common
prime `𝔭` with `dim R/𝔭 ≤ 1` lie on a common smooth projective curve datum.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Descent

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- The evaluation `R →+* k` of a `k`-point of `Spec R`. -/
def ptEval {R : Type u} [CommRing R] [Algebra k R] (w : constPts (Over.mk (specStruct k R)) k) :
    R →+* k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.comp
    ((Scheme.Hom.appTop w.left).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

/-- `w` and `w'` (`k`-points of `Spec R`) lie on a common curve datum: a smooth projective
geometrically irreducible curve `C`, a nonempty open `U ⊆ C`, a `k`-morphism `g : U ⟶ Spec R` and
`k`-points `c, c'` of `U` over `w, w'`. -/
def CurveJoined (R : Type u) [CommRing R] [Algebra k R]
    (w w' : constPts (Over.mk (specStruct k R)) k) : Prop :=
  ∃ (C : Over (Spec (CommRingCat.of k))) (_ : IsCurve k C.hom) (_ : IsProper C.hom)
      (_ : Smooth C.hom) (_ : GeometricallyIrreducible C.hom) (_ : IsProjectiveVariety k C.hom)
      (U : C.left.Opens)
      (g : (Over.mk (U.ι ≫ C.hom) : Over (Spec (CommRingCat.of k))) ⟶
        Over.mk (specStruct k R))
      (c c' : (Over.mk (specStruct k k) : Over (Spec (CommRingCat.of k))) ⟶
        Over.mk (U.ι ≫ C.hom)),
      c ≫ g = w ∧ c' ≫ g = w'

/-- Packaging: curve data in terms of plain scheme morphisms gives `CurveJoined`. -/
theorem curveJoined_of_data {R : Type u} [CommRing R] [Algebra k R]
    (w w' : constPts (Over.mk (specStruct k R)) k)
    (C : Scheme.{u}) (q : C ⟶ Spec (CommRingCat.of k)) [IsCurve k q] [IsProper q] [Smooth q]
    [GeometricallyIrreducible q] [IsProjectiveVariety k q]
    (U : C.Opens) (g : U.toScheme ⟶ Spec (CommRingCat.of R))
    (hg : g ≫ specStruct k R = U.ι ≫ q)
    (c c' : Spec (CommRingCat.of k) ⟶ U.toScheme)
    (hc : c ≫ U.ι ≫ q = specStruct k k) (hc' : c' ≫ U.ι ≫ q = specStruct k k)
    (hcw : c ≫ g = w.left) (hcw' : c' ≫ g = w'.left) :
    CurveJoined R w w' := by
  refine ⟨Over.mk q, ‹IsCurve k q›, ‹IsProper q›, ‹Smooth q›, ‹GeometricallyIrreducible q›,
    ‹IsProjectiveVariety k q›, U, Over.homMk g (by simpa using hg), Over.homMk c (by simpa using hc),
    Over.homMk c' (by simpa using hc'), ?_, ?_⟩
  · ext; simpa using hcw
  · ext; simpa using hcw'

/-- If the two points agree, they lie on a common curve datum (`ℙ¹` mapping to the point). -/
theorem curveJoined_of_eq {R : Type u} [CommRing R] [Algebra k R]
    (w : constPts (Over.mk (specStruct k R)) k) : CurveJoined R w w := by
  let q : projectiveSpaceOver 1 (Spec (CommRingCat.of k)) ⟶ Spec (CommRingCat.of k) :=
    projectiveSpaceOver 1 (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)
  let e : Over.mk q ≅ Over.mk q := Iso.refl _
  have h1 : IsCurve k q := ProjectiveLineCriterion.isCurve_of_iso_projectiveLine e
  have h2 : IsProper q := ProjectiveLineCriterion.isProper_of_iso_projectiveLine e
  have h3 : Smooth q := ProjectiveLineCriterion.smooth_of_iso_projectiveLine e
  have h4 : GeometricallyIrreducible q :=
    ProjectiveLineCriterion.geometricallyIrreducible_of_iso_projectiveLine e
  have h5 : IsProjectiveVariety k q := ⟨isProjectiveMorphism_projectiveSpaceOver 1 _⟩
  obtain ⟨s, hs⟩ := ProjectiveLineCriterion.exists_section_of_iso_projectiveLine e
  have hw : w.left ≫ specStruct k R = specStruct k k := by simpa using Over.w w
  have hss : specStruct k k = 𝟙 _ := by
    simp [specStruct, ← Spec.map_id]
  have hs' : s ≫ q = 𝟙 _ := hs
  let U : (projectiveSpaceOver 1 (Spec (CommRingCat.of k))).Opens := ⊤
  have hι : U.ι = (Scheme.topIso _).hom := rfl
  refine curveJoined_of_data w w (projectiveSpaceOver 1 (Spec (CommRingCat.of k))) q
    U (U.ι ≫ q ≫ w.left) ?_ (s ≫ (Scheme.topIso _).inv) (s ≫ (Scheme.topIso _).inv) ?_ ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, hw, hss]; simp
  · rw [hι]; simp [hs', hss]
  · rw [hι]; simp [hs', hss]
  · rw [hι]; simp; rw [← Category.assoc, hs', Category.id_comp]
  · rw [hι]; simp; rw [← Category.assoc, hs', Category.id_comp]

/-- **Node A.** Two `k`-points whose kernels contain a prime `𝔭` of `R` with `dim R/𝔭 ≤ 1` lie
on a common curve datum (normalization of the projective closure of `Spec R/𝔭`; if
`dim R/𝔭 = 0` use `ℙ¹` mapping to the point). -/
theorem curveJoined_of_prime [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : ringKrullDim (R ⧸ 𝔭) ≤ 1)
    (w w' : constPts (Over.mk (specStruct k R)) k)
    (hw : 𝔭 ≤ RingHom.ker (ptEval w)) (hw' : 𝔭 ≤ RingHom.ker (ptEval w')) :
    CurveJoined R w w' := by
  classical
  have hev : ∀ v : constPts (Over.mk (specStruct k R)) k,
      Spec.map (CommRingCat.ofHom (ptEval v)) = v.left := fun v =>
    spec_map_eq (A := CommRingCat.of k) (B := CommRingCat.of R) v.left
  have hss : specStruct k k = 𝟙 _ := by
    simp [specStruct, ← Spec.map_id]
  have hevalg : ∀ v : constPts (Over.mk (specStruct k R)) k,
      (ptEval v).comp (algebraMap k R) = RingHom.id k := by
    intro v
    have h1 : v.left ≫ specStruct k R = specStruct k k := by simpa using Over.w v
    rw [← hev v] at h1
    have h2 : Spec.map (CommRingCat.ofHom (ptEval v)) ≫ specStruct k R =
        Spec.map (CommRingCat.ofHom ((ptEval v).comp (algebraMap k R))) := by
      rw [specStruct, ← Spec.map_comp]; rfl
    have h3 : specStruct k k = Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
      rw [hss, ← Spec.map_id]; rfl
    rw [h2, h3] at h1
    exact congrArg (fun f => f.hom) (Spec.map_injective h1)
  haveI : IsDomain (R ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  let φ : R ⧸ 𝔭 →+* k := Ideal.Quotient.lift 𝔭 (ptEval w) hw
  let φ' : R ⧸ 𝔭 →+* k := Ideal.Quotient.lift 𝔭 (ptEval w') hw'
  have hφ : ∀ (v : constPts (Over.mk (specStruct k R)) k) (hv : 𝔭 ≤ RingHom.ker (ptEval v)),
      (Ideal.Quotient.lift 𝔭 (ptEval v) hv).comp (algebraMap k (R ⧸ 𝔭)) = RingHom.id k := by
    intro v hv
    ext a
    show Ideal.Quotient.lift 𝔭 (ptEval v) hv (Ideal.Quotient.mk 𝔭 (algebraMap k R a)) = a
    erw [Ideal.Quotient.lift_mk]
    exact congrArg (fun f => f a) (hevalg v)
  have hφmk : ∀ (v : constPts (Over.mk (specStruct k R)) k) (hv : 𝔭 ≤ RingHom.ker (ptEval v)),
      (Ideal.Quotient.lift 𝔭 (ptEval v) hv).comp (Ideal.Quotient.mk 𝔭) = ptEval v := fun v hv =>
    Ideal.Quotient.lift_comp_mk _ _ _
  have hd : ringKrullDim (R ⧸ 𝔭) = 0 ∨ ringKrullDim (R ⧸ 𝔭) = 1 := by
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ 𝔭) := ringKrullDim_nonneg_of_nontrivial
    generalize ringKrullDim (R ⧸ 𝔭) = d at *
    induction d using WithBot.recBotCoe with
    | bot => simp at h0
    | coe d =>
      induction d using ENat.recTopCoe with
      | top =>
        exfalso
        simp at h𝔭
        exact ENat.one_ne_top (WithBot.coe_injective h𝔭)
      | coe n =>
        norm_cast at *
        omega
  have hxs : ∀ (v : constPts (Over.mk (specStruct k R)) k) (hv : 𝔭 ≤ RingHom.ker (ptEval v)),
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift 𝔭 (ptEval v) hv)) ≫
        specStruct k (R ⧸ 𝔭) = 𝟙 _ := by
    intro v hv
    rw [specStruct, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact congrArg CommRingCat.ofHom (hφ v hv)
  have hxmk : ∀ (v : constPts (Over.mk (specStruct k R)) k) (hv : 𝔭 ≤ RingHom.ker (ptEval v)),
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift 𝔭 (ptEval v) hv)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔭)) = v.left := by
    intro v hv
    rw [← Spec.map_comp, ← hev v]
    congr 1
  rcases hd with hd | hd
  · -- dimension zero: `R ⧸ 𝔭` is a field, hence `w = w'`
    haveI : Ring.KrullDimLE 0 (R ⧸ 𝔭) := Ring.krullDimLE_iff.mpr (by simp [hd])
    have hF : IsField (R ⧸ 𝔭) := Ring.KrullDimLE.isField_of_isDomain
    letI : Field (R ⧸ 𝔭) := hF.toField
    have hinj : Function.Injective φ := φ.injective
    have hsurj : ∀ a : R ⧸ 𝔭, a = algebraMap k (R ⧸ 𝔭) (φ a) := fun a => by
      apply hinj
      have := congrArg (fun f => f (φ a)) (hφ w hw)
      simpa using this.symm
    have hφφ' : φ = φ' := by
      refine RingHom.ext fun a => ?_
      conv_rhs => rw [hsurj a]
      have := congrArg (fun f => f (φ a)) (hφ w' hw')
      simpa using this.symm
    have hpt : ptEval w = ptEval w' := by
      rw [← hφmk w hw, ← hφmk w' hw']
      exact congrArg (fun f => f.comp (Ideal.Quotient.mk 𝔭)) hφφ'
    have hww : w = w' := by
      ext : 1
      rw [← hev w, ← hev w', hpt]
    subst hww
    exact curveJoined_of_eq w
  · -- dimension one
    have hv : IsVariety k (specStruct k (R ⧸ 𝔭)) := isVariety_spec (k := k) (R ⧸ 𝔭)
    have hdim : topologicalKrullDim (Spec (CommRingCat.of (R ⧸ 𝔭))) = 1 :=
      (topologicalKrullDim_spec (R ⧸ 𝔭)).trans hd
    obtain ⟨C, q, h1, h2, h3, h4, h5, U, g, hg, c, c', hc, hc', hcx, hcx'⟩ :=
      exists_curve_over_curve (specStruct k (R ⧸ 𝔭)) hdim _ _ (hxs w hw) (hxs w' hw')
    have hmk : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔭)) ≫ specStruct k R =
        specStruct k (R ⧸ 𝔭) := by
      rw [specStruct, specStruct, ← Spec.map_comp]; rfl
    refine curveJoined_of_data w w' C q U (g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔭)))
      ?_ c c' (hc.trans hss.symm) (hc'.trans hss.symm) ?_ ?_
    · rw [Category.assoc, hmk, hg]
    · rw [← Category.assoc, hcx, hxmk w hw]
    · rw [← Category.assoc, hcx', hxmk w' hw']

end KLOS.AV

end
