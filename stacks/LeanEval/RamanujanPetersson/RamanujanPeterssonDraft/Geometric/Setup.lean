module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Defs
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport

set_option maxSynthPendingDepth 3

/-!
# Track G setup: the `j`-line `U = A¹ ∖ {0, 1728}` over `F_p`

* `jLineRing p = F_p[T][1/(T (T - 1728))]`, `jLine p = Spec (jLineRing p)`, the structure
  morphism `jLineHom p : jLine p ⟶ Spec F_p`, the big étale site `jLineSite p` containing it and
  `jLineObj p : (jLineSite p).Scheme`.
* `jLineBase p`: a geometric base point.
* For `t ∈ F_{p^N}` with `t ≠ 0, 1728`: the closed point `jLineClosed p N t` (the kernel of
  `T ↦ t`) and its Frobenius element `jLineFrob p N t = Fr_y ^ (N / deg y)` in `π₁(U)`.

The instances here are the setup nodes `G0.*` of `blueprint/G.md`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable (p : ℕ) [Fact p.Prime]

/-- `T (T - 1728) ∈ F_p[T]`. -/
abbrev jLineDisc : (ZMod p)[X] := Polynomial.X * (Polynomial.X - 1728)

/-- `F_p[T][1/(T (T - 1728))]`. -/
abbrev jLineRing : Type := Localization.Away (jLineDisc p)

/-- `U = A¹ ∖ {0, 1728}` over `F_p`. -/
abbrev jLine : Scheme := Spec (.of (jLineRing p))

/-- The structure morphism `U ⟶ Spec F_p`. -/
abbrev jLineHom : jLine p ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (jLineRing p)))

/-- The big étale site containing `U`. -/
abbrev jLineSite : BigEtaleSite.{0} := BigEtaleSite.containing (jLine p)

/-- `U` as an object of `jLineSite p`. -/
abbrev jLineObj : (jLineSite p).Scheme := ⟨jLine p, BigEtaleSite.contains_containing _⟩

theorem jLineDisc_ne_zero : jLineDisc p ≠ 0 := by
  refine mul_ne_zero Polynomial.X_ne_zero ?_
  have : (1728 : (ZMod p)[X]) = C 1728 := (map_ofNat C 1728).symm
  rw [this]; exact Polynomial.X_sub_C_ne_zero _

instance isDomain_jLineRing : IsDomain (jLineRing p) :=
  Stacks.GenericFiniteEtale.isDomain_away (ZMod p) (jLineDisc_ne_zero p)

/-- **G0.a** `U` is connected. -/
instance connectedSpace_jLine : ConnectedSpace (jLine p) := inferInstance

/-- **G0.b** `U` is Noetherian. -/
instance isNoetherian_jLine : IsNoetherian (jLine p) := inferInstance

/-- **G0.f** `U → Spec F_p` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_jLineHom : SmoothOfRelativeDimension 1 (jLineHom p) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away (ZMod p) (jLineDisc p)

instance smooth_jLineHom : Smooth (jLineHom p) := SmoothOfRelativeDimension.smooth 1 _

/-- **G0.c** `U → Spec F_p` is locally of finite type. -/
instance locallyOfFiniteType_jLineHom : LocallyOfFiniteType (jLineHom p) := inferInstance

/-- **G0.d** `U → Spec F_p` is quasi-compact. -/
instance quasiCompact_jLineHom : QuasiCompact (jLineHom p) := inferInstance

/-- **G0.e** `U → Spec F_p` is separated. -/
instance isSeparated_jLineHom : IsSeparated (jLineHom p) := inferInstance

/-- A geometric base point of `U`. -/
def jLineBase : GeometricPoint (jLine p) :=
  (jLine p).algClosedPoint (Classical.arbitrary _)

/-- `#F_p = p ^ 1`. -/
theorem jLine_card : Fintype.card (ZMod p) = p ^ 1 := by simp

variable {p}

/-- The points `t ∈ F_{p^N}` of `U`: `t ≠ 0, 1728`. -/
abbrev JPoint (N : ℕ) : Type := {t : GaloisField p N // t ≠ 0 ∧ t ≠ 1728}

/-- **G0.g** `t (t - 1728)` is a unit in `F_{p^N}` for `t ∈ U(F_{p^N})`. -/
theorem isUnit_jLineDisc_eval {N : ℕ} (t : JPoint (p := p) N) :
    IsUnit ((jLineDisc p).eval₂ (algebraMap (ZMod p) (GaloisField p N)) t.1) := by
  have h1 : (1728 : GaloisField p N) = algebraMap (ZMod p) (GaloisField p N) 1728 := (map_ofNat _ 1728).symm
  have h2 : t.1 - 1728 ≠ 0 := sub_ne_zero.2 t.2.2
  simp only [jLineDisc, eval₂_mul, eval₂_X, eval₂_sub]
  rw [show (1728 : (ZMod p)[X]) = C 1728 from (map_ofNat C 1728).symm, eval₂_C, ← h1]
  exact (isUnit_iff_ne_zero.2 (mul_ne_zero t.2.1 h2))

/-- The evaluation `F_p[T][1/(T (T-1728))] → F_{p^N}`, `T ↦ t`. -/
def jLineEval {N : ℕ} (t : JPoint (p := p) N) : jLineRing p →+* GaloisField p N :=
  IsLocalization.Away.lift (jLineDisc p)
    (g := Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p N)) t.1)
    (isUnit_jLineDisc_eval t)

/-- The point of `U` below `t ∈ U(F_{p^N})`: the kernel of `T ↦ t`. -/
def jLinePt {N : ℕ} (t : JPoint (p := p) N) : jLine p :=
  ⟨RingHom.ker (jLineEval t), RingHom.ker_isPrime _⟩

/-- **G0.h** The point below `t` is closed. -/
theorem jLinePt_mem_closedPoints {N : ℕ} (t : JPoint (p := p) N) :
    jLinePt t ∈ closedPoints (jLine p) := by
  haveI : Finite (GaloisField p N) := inferInstance
  haveI : (RingHom.ker (jLineEval t)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (jLineEval t)).IsMaximal := by
    haveI : IsDomain (jLineRing p ⧸ RingHom.ker (jLineEval t)) :=
      Ideal.Quotient.isDomain _
    haveI : Finite (jLineRing p ⧸ RingHom.ker (jLineEval t)) :=
      Finite.of_injective _ (RingHom.kerLift_injective (jLineEval t))
    haveI := Fintype.ofFinite (jLineRing p ⧸ RingHom.ker (jLineEval t))
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨_, ‹_›⟩).2 hmax

/-- The closed point below `t ∈ U(F_{p^N})`. -/
def jLineClosed {N : ℕ} (t : JPoint (p := p) N) : closedPoints (jLine p) :=
  ⟨jLinePt t, jLinePt_mem_closedPoints t⟩

/-- The Frobenius element of `π₁(U)` at `t ∈ U(F_{p^N})`: `Fr_y ^ (N / deg y)`, `y` the closed point
below `t` and `Fr_y` its geometric Frobenius (`geometricFrobeniusFamily`). -/
def jLineFrob {N : ℕ} (t : JPoint (p := p) N) : EtaleFundamentalGroup (jLine p) (jLineBase p) :=
  geometricFrobeniusFamily (jLineHom p) (jLineBase p) (jLineClosed t) ^
    (N / residueDegree (jLineHom p) (jLinePt t))

end RamanujanPetersson
