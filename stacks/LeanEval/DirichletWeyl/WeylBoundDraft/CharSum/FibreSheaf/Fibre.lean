module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenCurve
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The fibre of `π : X'_g → U_g` over a point is `𝔸¹ ∖ {0, 1, 1/r}` (BLUEPRINT-CS-L1.md, leaf A2')

For a commutative ring `R` and `a ∈ R` let `fibrePoly a = w (w - 1) (a w - 1) ∈ R[w]` and
`famRing a = R[w][1 / fibrePoly a]`, the coordinate ring of `{w(w-1)(aw-1) ≠ 0} ⊆ 𝔸¹_R`.
Base change along any `R → K` is `famRing (image of a)` over `K`
(`isPushout_famRing`), hence on schemes the fibre of `Spec (famRing a) → Spec R` over a point
`Spec K → Spec R` is `D(w(w-1)(bw-1)) ⊆ 𝔸¹_K`, `b` the image of `a`
(`isPullback_famRing`).  For the line `U_g` and `a = r` this identifies the fibre of
`X'_g = {(r,w)}` over a point with the curve `𝔸¹ ∖ {0, 1, 1/r}` over the residue field.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace DirichletWeylBound.CharSum

section Generic

variable {R : Type*} [CommRing R]

/-- `w (w - 1) (a w - 1) ∈ R[w]`. -/
def fibrePoly (a : R) : R[X] :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.C a * Polynomial.X - 1)

theorem map_fibrePoly {K : Type*} [CommRing K] (φ : R →+* K) (a : R) :
    (fibrePoly a).map φ = fibrePoly (φ a) := by
  simp [fibrePoly]

/-- `R[w][1 / (w (w-1) (a w - 1))]`. -/
abbrev famRing (a : R) : Type _ := Localization.Away (fibrePoly a)

universe u

section Base

variable {R K : Type u} [CommRing R] [CommRing K]

theorem mapRingHom_fibrePoly (φ : R →+* K) (a : R) :
    Polynomial.mapRingHom φ (fibrePoly a) = fibrePoly (φ a) := map_fibrePoly φ a

instance isLocalizationAway_map_fibrePoly (φ : R →+* K) (a : R) :
    IsLocalization.Away (Polynomial.mapRingHom φ (fibrePoly a)) (famRing (φ a)) := by
  rw [mapRingHom_fibrePoly]; infer_instance

/-- The map `R[w][1/f_a] → K[w][1/f_{φ a}]` induced by `φ : R → K`. -/
def famMap (φ : R →+* K) (a : R) : famRing a →+* famRing (φ a) :=
  IsLocalization.Away.map (famRing a) (famRing (φ a)) (Polynomial.mapRingHom φ) (fibrePoly a)

/-- The `famRing a`-algebra structure on `famRing (algebraMap R K a)` through `famMap`. -/
instance famAlgebra [Algebra R K] (a : R) : Algebra (famRing a) (famRing (algebraMap R K a)) :=
  (famMap (algebraMap R K) a).toAlgebra

theorem famMap_algebraMap [Algebra R K] (a : R) (y : R[X]) :
    famMap (algebraMap R K) a (algebraMap R[X] (famRing a) y) =
      algebraMap K[X] (famRing (algebraMap R K a)) (Polynomial.mapRingHom (algebraMap R K) y) :=
  IsLocalization.map_eq (S := famRing a) (Q := famRing (algebraMap R K a))
    (M := Submonoid.powers (fibrePoly a))
    (T := Submonoid.powers (Polynomial.mapRingHom (algebraMap R K) (fibrePoly a)))
    (by rintro x ⟨n, rfl⟩; exact ⟨n, by simp⟩) y

instance famScalarTower [Algebra R K] (a : R) :
    IsScalarTower R (famRing a) (famRing (algebraMap R K a)) := by
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  change algebraMap R (famRing (algebraMap R K a)) x = famMap (algebraMap R K) a
      (algebraMap R (famRing a) x)
  rw [IsScalarTower.algebraMap_apply R R[X] (famRing a), famMap_algebraMap,
    IsScalarTower.algebraMap_apply R K[X] (famRing (algebraMap R K a))]
  simp

instance isPushout_famRing_algebra [Algebra R K] (a : R) :
    Algebra.IsPushout R (famRing a) K (famRing (algebraMap R K a)) := by
  have hmap := famMap_algebraMap (K := K) a
  have hsm3 : IsScalarTower R[X] (famRing a) (famRing (algebraMap R K a)) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    change algebraMap R[X] (famRing (algebraMap R K a)) x = famMap (algebraMap R K) a
        (algebraMap R[X] (famRing a) x)
    rw [hmap, IsScalarTower.algebraMap_apply R[X] K[X] (famRing (algebraMap R K a))]
    rfl
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid K[X] (Submonoid.powers (fibrePoly a)))
      (famRing (algebraMap R K a)) := by
    have : Algebra.algebraMapSubmonoid K[X] (Submonoid.powers (fibrePoly a)) =
        Submonoid.powers (fibrePoly (algebraMap R K a)) := by
      rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
      congr 1
      exact map_fibrePoly (algebraMap R K) a
    rw [this]; infer_instance
  have h1 : Algebra.IsPushout R[X] (famRing a) K[X] (famRing (algebraMap R K a)) := by
    have := (Algebra.isLocalization_iff_isPushout (R := R[X]) (S := Submonoid.powers (fibrePoly a))
      (A := famRing a) (T := K[X]) (B := famRing (algebraMap R K a))).1 hloc
    exact this.symm
  exact (Algebra.IsPushout.comp_iff (R := R) (S := R[X]) (R' := K) (S' := K[X])
      (T := famRing a) (T' := famRing (algebraMap R K a))).2 h1

theorem isPushout_famRing [Algebra R K] (a : R) :
    IsPushout (CommRingCat.ofHom (algebraMap R (famRing a))) (CommRingCat.ofHom (algebraMap R K))
      (CommRingCat.ofHom (famMap (algebraMap R K) a))
      (CommRingCat.ofHom (algebraMap K (famRing (algebraMap R K a)))) := by
  exact CommRingCat.isPushout_of_isPushout R (famRing a) K (famRing (algebraMap R K a))

/-- **The fibre of `Spec (famRing a) → Spec R` over a prime `𝔭`** is `D(w(w-1)(bw-1)) ⊆ 𝔸¹_{κ(𝔭)}`,
`b` the image of `a` in the residue field: an isomorphism of arrows over `Spec κ(𝔭)`. -/
noncomputable def fibreFamIso (a : R) (𝔭 : PrimeSpectrum R) :
    Arrow.mk ((Spec.map (CommRingCat.ofHom (algebraMap R (famRing a)))).fiberToSpecResidueField 𝔭) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom
        (algebraMap 𝔭.asIdeal.ResidueField (famRing
            (algebraMap R 𝔭.asIdeal.ResidueField a))))) := by
  letI := famAlgebra (K := 𝔭.asIdeal.ResidueField) a
  refine Spec.fiberToSpecResidueFieldIso R (famRing a) 𝔭 ≪≫ ?_
  haveI := (isPushout_famRing_algebra (K := 𝔭.asIdeal.ResidueField) a).symm
  let e := Algebra.IsPushout.equiv R 𝔭.asIdeal.ResidueField (famRing a)
    (famRing (algebraMap R 𝔭.asIdeal.ResidueField a))
  refine Arrow.isoMk (Scheme.Spec.mapIso (e.toRingEquiv.toCommRingCatIso).op.symm) (Iso.refl _) ?_
  simp only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id]
  change Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact e.symm.commutes x

end Base

section Points

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem fibrePoly_ne_zero (b : K) : fibrePoly b ≠ 0 := by
  have h1 : (Polynomial.X - 1 : K[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : K)
  refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1) ?_
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

theorem eval_fibrePoly (b w : L) : (fibrePoly b).eval w = w * (w - 1) * (b * w - 1) := by
  simp [fibrePoly]

/-- **Rational points of the fibre.**  The `K`-algebra maps `K[w][1/(w(w-1)(bw-1))] → L` are the
`w ∈ L` with `w (w-1) (b w - 1) ≠ 0`, where `b ∈ K ⊆ L`. -/
theorem algebraMap_C_famRing (b c : K) :
    algebraMap K[X] (famRing b) (Polynomial.C c) = algebraMap K (famRing b) c := by
  rw [IsScalarTower.algebraMap_apply K K[X] (famRing b)]
  rfl

noncomputable def famPointsEquiv (b : K) :
    (famRing b →ₐ[K] L) ≃ {w : L // w * (w - 1) * (algebraMap K L b * w - 1) ≠ 0} where
  toFun φ := ⟨φ (algebraMap K[X] (famRing b) Polynomial.X), by
    have hu : IsUnit (algebraMap K[X] (famRing b) (fibrePoly b)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have := (hu.map φ).ne_zero
    convert this using 1
    simp only [fibrePoly, map_mul, map_sub, map_one, algebraMap_C_famRing, AlgHom.commutes]⟩
  invFun w :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (fibrePoly b)) (S := famRing b)
      (f := Polynomial.aeval w.1) (by
        rintro ⟨_, n, rfl⟩
        simp only [map_pow]
        refine IsUnit.pow n (isUnit_iff_ne_zero.2 ?_)
        simpa [fibrePoly] using w.2)
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (fibrePoly b))
    apply Polynomial.algHom_ext
    exact (IsLocalization.lift_eq _ _).trans (by simp; rfl)
  right_inv w := by
    apply Subtype.ext
    simp

end Points

section Scheme

variable (R : Type u) [CommRing R] (a : R)

instance finiteType_famRing : Algebra.FiniteType R (famRing a) :=
  Algebra.FiniteType.trans (S := R[X]) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (fibrePoly a)) _)

/-- The structure morphism `Spec R[w][1/(w(w-1)(aw-1))] ⟶ Spec R`. -/
abbrev famStructure : Spec (.of (famRing a)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (famRing a)))

instance : LocallyOfFiniteType (famStructure R a) := by
  rw [famStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance : QuasiCompact (famStructure R a) := by
  unfold famStructure; infer_instance

instance : IsSeparated (famStructure R a) := by
  unfold famStructure; infer_instance

instance : IsAffineHom (famStructure R a) := by
  unfold famStructure; infer_instance

variable {R}

/-- **Base change of the family** `Spec (famRing a) → Spec R` along `Spec K → Spec R`
is the family `Spec (famRing (image a)) → Spec K`. -/
theorem isPullback_famStructure {K : Type u} [CommRing K] [Algebra R K] :
    IsPullback (Spec.map (CommRingCat.ofHom (famMap (algebraMap R K) a)))
      (famStructure K (algebraMap R K a))
      (famStructure R a) (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_famRing a)

end Scheme

end Generic

section Line

variable {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X])

/-- The coordinate `r` on `U_g`. -/
def lineParam : lineRing p g := algebraMap (ZMod p)[X] (lineRing p g) Polynomial.X

/-- `X'_g = {(r, w) : r ∈ U_g, w (w-1) (r w - 1) ≠ 0}`: the family of curves over `U_g`. -/
abbrev famScheme : Scheme := Spec (.of (famRing (lineParam g)))

/-- `π : X'_g ⟶ U_g`, `(r, w) ↦ r`. -/
abbrev famHom : famScheme g ⟶ lineScheme p g := famStructure (lineRing p g) (lineParam g)

variable {g}

theorem lineEval_lineParam {N : ℕ} (r : LinePoint g N) : lineEval r (lineParam g) = r.1 := by
  simp [lineParam, lineEval, IsLocalization.Away.lift]

/-- **The fibre of `π : X'_g → U_g` over a point `y` is `𝔸¹ ∖ {0, 1, 1/r}` over `κ(y)`** (as an
arrow
over `Spec κ(y)`): `D(w(w-1)(bw-1)) ⊆ 𝔸¹_{κ(y)}`, with `b = r(y) ∈ κ(y)`. -/
noncomputable abbrev famFibreIso (y : PrimeSpectrum (lineRing p g)) :
    Arrow.mk ((famHom g).fiberToSpecResidueField y) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap y.asIdeal.ResidueField
        (famRing (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))))) :=
  fibreFamIso (lineParam g) y

/-- **Base change of `π` along a rational point** `r ∈ U_g(𝔽_{p^N})`: the family restricted to
`r` is `D(w(w-1)(rw-1)) ⊆ 𝔸¹_{𝔽_{p^N}}`. -/
theorem isPullback_famHom_lineEval {N : ℕ} (r : LinePoint g N) :
    letI : Algebra (lineRing p g) (GaloisField p N) := (lineEval r).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom (famMap (lineEval r) (lineParam g))))
      (famStructure (GaloisField p N) (lineEval r (lineParam g)))
      (famHom g) (Spec.map (CommRingCat.ofHom (lineEval r))) := by
  let : Algebra (lineRing p g) (GaloisField p N) := (lineEval r).toAlgebra
  exact isPullback_famStructure (K := GaloisField p N) (lineParam g)

/-- The `𝔽_{p^N}`-points of the fibre over `r ∈ U_g(𝔽_{p^N})` are `{w : w (w-1) (r w - 1) ≠ 0}`. -/
noncomputable def famFibrePointsEquiv {N : ℕ} (r : LinePoint g N) :
    (famRing (lineEval r (lineParam g)) →ₐ[GaloisField p N] GaloisField p N) ≃
      {w : GaloisField p N // w * (w - 1) * (r.1 * w - 1) ≠ 0} :=
  (famPointsEquiv (L := GaloisField p N) (lineEval r (lineParam g))).trans
    (Equiv.subtypeEquivRight fun w => by
      simp [lineEval_lineParam])

/-- `X'_g` lies in the big étale site containing `U_g`. -/
theorem famScheme_contains (g : (ZMod p)[X]) [Fact (g ≠ 0)] : (lineSite p g).Contains
    (famScheme g) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (famHom g) (lineObj p g).property

/-- `X'_g` as an object of `lineSite p g`. -/
abbrev famObj (g : (ZMod p)[X]) [Fact (g ≠ 0)] : (lineSite p g).Scheme :=
  ⟨famScheme g, famScheme_contains g⟩

end Line

section Curve

variable {K : Type} [Field K] (b : K)

/-- The fibre `D(w(w-1)(bw-1)) ⊆ 𝔸¹_K` is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_famStructure :
    SmoothOfRelativeDimension 1 (famStructure K b) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away K (fibrePoly b)

/-- The fibre `𝔸¹_K ∖ {0, 1, 1/b}` is a curve over `K`. -/
theorem isCurve_famStructure : IsCurve K (famStructure K b) :=
  Stacks.GenericFiniteEtale.isCurve_specMap_away K (fibrePoly_ne_zero b)

/-- The fibre is geometrically connected: after any base change `K → K'` it stays connected. -/
theorem connectedSpace_pullback_famStructure (K' : Type) [Field K'] [Algebra K K'] :
    ConnectedSpace ↥(Limits.pullback (famStructure K b)
        (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :=
  Stacks.GenericFiniteEtale.connectedSpace_pullback_specMap_away K (fibrePoly_ne_zero b) K'

end Curve

end DirichletWeylBound.CharSum
