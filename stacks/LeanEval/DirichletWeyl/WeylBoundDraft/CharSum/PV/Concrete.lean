module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Cohomology
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Representation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Main
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.IsogenyStalk
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.DeligneFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheafPurity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Excision
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.LerayTwoRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Dimension
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.PiFibreAlg
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.FibreGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheafLeray
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoPunctual
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.SecondMomentSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.TPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.FibreNormDet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.FibreSumGalois
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.FrobTransport
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.FrobeniusPair
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriek
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactificationChangeLinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.TowerLocallyConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.TorsionUniform
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
import Mathlib

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-!
# PV-a (I1): the base `T' = Spec 𝔽_p[r][1/(r(r-1))]`, the projection `π : X' → T'` and `F = R¹π_! 𝓛`

Skeleton for the concrete `PVInput`.  Everything is stated in the big étale site
`pvSite p = BigEtaleSite.ofSet {X', T'}` containing both schemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale

namespace DirichletWeylBound.CharSum.Sheaf

variable (p : ℕ) [Fact p.Prime]

/-- The ring map `𝔽_p[r][1/(r(r-1))] → O(X')`, `r ↦ r`. -/
def piRingHom : tRing p →+* arrangementRing (ZMod p) :=
  IsLocalization.Away.lift (S := tRing p) ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1))
    (g := (Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (MvPolynomial.X 0)) : Polynomial (ZMod p) →ₐ[ZMod p] arrangementRing (ZMod p)).toRingHom)
    (by
      have h0 := isUnit_unitElt (p := p) 0
      have h1 := (isUnit_unitElt (p := p) 1).neg
      have := h0.mul h1
      simp only [unitElt] at this
      have e : (Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) (ZMod p))
          (arrangementRing (ZMod p)) (MvPolynomial.X 0))).toRingHom
          ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)) =
          algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
            (MvPolynomial.X 0) *
          -(algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
            (1 - MvPolynomial.X 0)) := by
        simp
      rw [e]
      simpa using this)

theorem piRingHom_X : piRingHom p (algebraMap (Polynomial (ZMod p)) (tRing p) Polynomial.X) =
    algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p)) (MvPolynomial.X 0) := by
  unfold piRingHom
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  simp

/-- The projection `π : X' → T'`, `(r, w) ↦ r`. -/
def piMap : arrangementScheme (ZMod p) ⟶ tScheme p := Spec.map (CommRingCat.ofHom (piRingHom p))

/-- The big étale site containing `X'` and `T'` (same as `xSite`). -/
abbrev pvSite : BigEtaleSite.{0} := xSite p

/-- `X'` as an object of `pvSite p`. -/
abbrev pvX : (pvSite p).Scheme := xObj p

/-- `T'` as an object of `pvSite p`. -/
abbrev pvT : (pvSite p).Scheme :=
  ⟨tScheme p, BigEtaleSite.contains_ofSet _ (by simp)⟩

/-- `π : X' ⟶ T'` as a morphism of `pvSite p`. -/
def pvPi : pvX p ⟶ pvT p := ⟨piMap p⟩

instance : IsNoetherian (tScheme p) := by
  unfold tScheme; infer_instance

instance : JacobsonSpace (tScheme p) := by
  unfold tScheme
  haveI : IsJacobsonRing (tRing p) := isJacobsonRing_of_finiteType (A := ZMod p)
  exact inferInstanceAs (JacobsonSpace (PrimeSpectrum (tRing p)))

lemma piRingHom_finiteType : (piRingHom p).FiniteType := by
  have h : (piRingHom p).comp (algebraMap (ZMod p) (tRing p)) =
      algebraMap (ZMod p) (arrangementRing (ZMod p)) := Subsingleton.elim _ _
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap (ZMod p) (tRing p)) ?_
  rw [h]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance : LocallyOfFiniteType (piMap p) := by
  rw [piMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact piRingHom_finiteType p

instance : QuasiCompact (piMap p) := by
  unfold piMap; infer_instance

instance : IsSeparated (piMap p) := by
  unfold piMap; infer_instance

instance : LocallyOfFiniteType ((pvSite p).inclusion.map (pvPi p)) :=
  inferInstanceAs (LocallyOfFiniteType (piMap p))

instance : QuasiCompact ((pvSite p).inclusion.map (pvPi p)) :=
  inferInstanceAs (QuasiCompact (piMap p))

instance : IsSeparated ((pvSite p).inclusion.map (pvPi p)) :=
  inferInstanceAs (IsSeparated (piMap p))

/-- A compactification of `π` (Nagata, via cofilteredness of compactifications). -/
def pvComp : CompactificationOf (Over.mk ((pvSite p).inclusion.map (pvPi p))) :=
  have hc : CompactSpace (tScheme p) := inferInstanceAs (CompactSpace (Spec (.of (tRing p))))
  have hq : QuasiSeparatedSpace (tScheme p) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (tRing p))))
  have : IsCofiltered (CompactificationOf (Over.mk ((pvSite p).inclusion.map (pvPi p)))) :=
    @isCofiltered_compactificationOf _ _ ((pvSite p).inclusion.map (pvPi p)) hc hq
      (inferInstanceAs (IsSeparated (piMap p))) (inferInstanceAs (LocallyOfFiniteType (piMap p)))
      (inferInstanceAs (QuasiCompact (piMap p)))
  Classical.choice IsCofiltered.nonempty

instance : QuasiCompact (tStructure p) := by
  unfold tStructure; infer_instance

instance : IsSeparated (tStructure p) := by
  unfold tStructure; infer_instance

/-- A compactification of `T' → Spec 𝔽_p`. -/
def tComp : CompactificationOf (Over.mk (tStructure p)) :=
  Classical.choice IsCofiltered.nonempty

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
  (hρ : Continuous ρ)

/-- The Kummer sheaf as an `ℓ`-adic sheaf on `X'` in the site `pvSite p`. -/
def pvL : LAdicSheaf (pvSite p) (pvX p) ℓ :=
  LAdicSheaf.representationSheaf (pvSite p) (pvX p) (xBase p) ρ hρ

/-- `F = R¹π_! 𝓛` on `T'`. -/
def pvF : LAdicSheaf (pvSite p) (pvT p) ℓ :=
  LAdicSheaf.higherDirectImageShriek (pvSite p) ℓ (pvPi p) (pvComp p) (pvL p ℓ ρ hρ) 1

/-- `B i = H^i_c(T'_{k̄}, R¹π_! 𝓛)`. -/
abbrev pvB (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) (pvT p) ℓ
    (tStructure p) (tComp p) (AlgebraicClosure (ZMod p)) (pvF p ℓ ρ hρ) i

/-- `A i = H^i_c(X'_{k̄}, 𝓛)` computed in the site `pvSite p`. -/
abbrev pvA (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) (pvX p) ℓ
    (arrangementStructure (ZMod p)) (xComp p) (AlgebraicClosure (ZMod p)) (pvL p ℓ ρ hρ) i

variable {p ℓ ρ hρ}

/-- (general) A constructible `ℓ`-adic sheaf on a noetherian Jacobson scheme whose rational
stalks vanish at all closed points is uniformly `ℓ^N`-torsion on every level of its `ℓ`-adic tower.
Proof sketch: levels are constructible; torsion stalks at closed points ⇒ torsion stalks everywhere
(Jacobson, constructible support closed under specialisation-generisation) and uniform `N` by
noetherianity. -/
theorem LAdicSheaf.exists_pow_smul_id_eq_zero_of_rationalStalk_closedPoints
    {B : BigEtaleSite.{0}} {ℓ : ℕ} [Fact ℓ.Prime]
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    (W : B.Scheme) [IsNoetherian W.1] [JacobsonSpace W.1] (G : LAdicSheaf B W ℓ)
    (h : ∀ w : closedPoints W.1, Subsingleton
      (LAdicSheaf.rationalStalkLeft B W ℓ G (Stacks.Frobenius.geometricPointAt W.1 w.1))) :
    ∃ N : ℕ, ∀ m : ℕᵒᵖ,
      ((ℓ ^ N : ℤ_[ℓ]) • 𝟙 ((LAdicSheaf.padicTower B W ℓ G).obj m) = 0) := by
  obtain ⟨N, hN⟩ := DirichletWeylBound.CharSum.PV.LAdicSheaf.exists_pow_smul_id_eq_zero_aux G h
  refine ⟨N, fun m => ?_⟩
  have h1 : (ℓ ^ N) • 𝟙 (LAdicSheaf.padicTower B W ℓ G) = 0 := by
    have := congrArg (LAdicSheaf.padicTowerMap (B := B) (X := W) (ℓ := ℓ)) hN
    rwa [LAdicSheaf.padicTowerMap_nsmul, LAdicSheaf.padicTowerMap_id,
      LAdicSheaf.padicTowerMap_zero] at this
  have h2 := congrArg (fun α => α.app m) h1
  simp only [NatTrans.app_nsmul, NatTrans.id_app, NatTrans.app_zero] at h2
  rw [show ((ℓ ^ N : ℤ_[ℓ])) = ((ℓ ^ N : ℕ) : ℤ_[ℓ]) by push_cast; rfl, Nat.cast_smul_eq_nsmul]
  exact h2

/-- (fibre geometry) The fibre of `π : X' → T'` over a closed point `w` is the connected affine
smooth curve `𝔸¹ ∖ {0, 1, 1/r(w)}` over `κ(w)`, geometrically connected.  Proof: base change
(`isPullback_famStructure`, `smoothOfRelativeDimension_famStructure`, `connectedSpace_pullback_famStructure`)
along `κ(w)`-point of `T'` after identifying `X' = Spec 𝔽_p[r][1/(r(r-1))][w][1/(w(w-1)(rw-1))]`
(`famRing`, `FibreSheaf/Fibre.lean`) over `T'`. -/
theorem pv_fibre_geometry (w : closedPoints (tScheme p)) :
    ConnectedSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1) ∧
    IsAffine (((pvSite p).inclusion.map (pvPi p)).fiber w.1) ∧
    SmoothOfRelativeDimension 1 (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) ∧
    ∀ (K : Type) [Field K] [Algebra ((tScheme p).residueField w.1) K],
      ConnectedSpace ↥(Limits.pullback
        (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
        (Spec.map (CommRingCat.ofHom (algebraMap ((tScheme p).residueField w.1) K)))) := by
  classical
  letI : Algebra (tRing p) (arrangementRing (ZMod p)) := (piRingHom p).toAlgebra
  obtain ⟨e, he⟩ := exists_ringEquiv_arrangementRing_famRing p (piRingHom p) (piRingHom_X p)
  let e' : arrangementRing (ZMod p) ≃ₐ[tRing p] famRing (tR p) :=
    { e with commutes' := fun t => he t }
  let α := fibreArrowIso (tR p) e' w.1
  set b : w.1.asIdeal.ResidueField := algebraMap (tRing p) w.1.asIdeal.ResidueField (tR p) with hb
  change ConnectedSpace ((piMap p).fiber w.1) ∧ IsAffine ((piMap p).fiber w.1) ∧
    SmoothOfRelativeDimension 1 ((piMap p).fiberToSpecResidueField w.1) ∧ _
  let i : (piMap p).fiber w.1 ≅ Spec (CommRingCat.of (famRing b)) := Arrow.leftFunc.mapIso α
  haveI : IsDomain (famRing b) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (fibrePoly b))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (fibrePoly_ne_zero b))
  haveI : ConnectedSpace (Spec (CommRingCat.of (famRing b))) := inferInstance
  haveI : IsAffine (Spec (CommRingCat.of (famRing b))) := inferInstance
  refine ⟨(i.hom.homeomorph.connectedSpace_iff).2 inferInstance, IsAffine.of_isIso i.hom, ?_, ?_⟩
  · haveI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).respectsIso
    exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension 1) α).2
      (smoothOfRelativeDimension_famStructure b)
  · intro K _ _
    exact connectedSpace_pullback_of_arrowIso _ b α K _

instance : ConnectedSpace ((pvSite p).inclusion.obj (pvX p)) :=
  inferInstanceAs (ConnectedSpace (arrangementScheme (ZMod p)))

/-- The restriction of `ρ` to the fibre `Y = π⁻¹(w)` at the geometric point `x`, via the change of
base point `t : x_{X'} ≅ f(x)`: `ρ ∘ φ_t ∘ (fiberι)_*`. -/
def pvFibreRep (w : closedPoints (tScheme p))
    [ConnectedSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    (x : GeometricPoint (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    (t : finiteEtaleFiberFunctor (xBase p) ≅
      finiteEtaleFiberFunctor (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1))) :
    EtaleFundamentalGroup (((pvSite p).inclusion.map (pvPi p)).fiber w.1) x →*
      GL (Fin 1) ℚ_[ℓ] :=
  (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom).comp
    (etaleFundamentalGroupMap (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) x).toMonoidHom

section FibreFrobenius

/-- (Frobenius transport) Let `z` be a closed point of the fibre `Y = π⁻¹(w)` and `y` its image
in `X'`.  The geometric Frobenius element `F_z ∈ π₁(Y, x)` of `z` (for `Y → Spec κ(w)`) maps under
`pvFibreRep = ρ ∘ φ_t ∘ (fiberι)_*` to the Frobenius value of the closed point `y`:
`ι (pvFibreRep F_z) = frobValue (pyTuple χ ψ) y`.  Proof sketch: `κ(y) = κ(z)` (fibre points), hence
`(fiberι)_* F_z` is conjugate to `F_y` (functoriality of the Frobenius data, `frobeniusDataOfPath`), and
`ρ` is a character (`GL₁` abelian), then `hFrob`. -/
theorem pv_fibreRep_frobenius_value (χ ψ : MulChar (ZMod p) ℂ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (w : closedPoints (tScheme p))
    [ConnectedSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [Finite (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))]
    [@LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    (x : GeometricPoint (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    (t : finiteEtaleFiberFunctor (xBase p) ≅
      finiteEtaleFiberFunctor (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1)))
    (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    (y : closedPoints (arrangementScheme (ZMod p)))
    (hy : y.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1) :
    ι (((pvFibreRep (ρ := ρ) w x t
      (geometricFrobeniusFamily (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
        x z) : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
      frobValue (Assembly.pyTuple χ ψ) y := by
  rw [← hFrob y]
  exact congrArg (fun A : GL (Fin 1) ℚ_[ℓ] => ι ((A : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0))
    (DirichletWeylBound.CharSum.map_etaleFundamentalGroupBasePointHom_map_geometricFrobeniusFamily
      (arrangementStructure (ZMod p))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
      (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) x (xBase p) t ρ z y hy)

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} [ConnectedSpace Y]
  (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint Y) in
/-- (Frobenius elements of equal degree have equal image in `π₁(Spec k)`) For closed points
`z, z'` of a connected `Y` of finite type over a finite field `k` with the same residue degree over `k`,
the geometric Frobenius elements `F_z, F_z' ∈ π₁(Y, x)` have the same image in `π₁(Spec k, f x)`.
Proof sketch: both map to a conjugate of `Φ_k^{-d}` (`d` the common degree; functoriality of
`frobeniusDataOfPath` for `f`, `κ(f z) = k`), and `π₁(Spec k) = Ẑ` is commutative
(`dense_zpowers_finiteFieldFrobenius`, `FiniteFieldFrobeniusDense.lean`). -/
theorem etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_of_residueDegree_eq
    (z z' : closedPoints Y) (h : residueDegree f z.1 = residueDegree f z'.1) :
    etaleFundamentalGroupMap f x (geometricFrobeniusFamily f x z) =
      etaleFundamentalGroupMap f x (geometricFrobeniusFamily f x z') := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨n, -, hq⟩ := FiniteField.card k p
  haveI := Stacks.EtaleCohomology.finite_residueField f z.1 z.2
  haveI := Stacks.EtaleCohomology.finite_residueField f z'.1 z'.2
  rw [etaleFundamentalGroupMap_geometricFrobeniusFamily p n hq f x z,
    etaleFundamentalGroupMap_geometricFrobeniusFamily p n hq f x z', h]

theorem hom_to_spec_zmod_ext {X : Scheme.{0}} (f g : X ⟶ Spec (.of (ZMod p))) : f = g := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (ZMod p))).inv]
  exact CommRingCat.hom_ext (RingHom.ext_zmod _ _)

theorem exists_fibre_closedPoint {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) (hx : IsClosed ({x} : Set X))
    (s : Y) (hs : f x = s) :
    ∃ z : f.fiber s, IsClosed ({z} : Set (f.fiber s)) ∧ f.fiberι s z = x := by
  subst hs
  refine ⟨f.asFiber x, ?_, f.fiberι_asFiber x⟩
  rw [← (f.fiberHomeo (f x)).isClosed_image, Set.image_singleton]
  have : f.fiberHomeo (f x) (f.asFiber x) = (⟨x, Set.mem_singleton _⟩ : f ⁻¹' {f x}) :=
    Subtype.ext (f.fiberι_asFiber x)
  rw [this]
  have : ({(⟨x, Set.mem_singleton _⟩ : f ⁻¹' {f x})} : Set (f ⁻¹' {f x})) = Subtype.val ⁻¹' {x} := by
    ext ⟨a, ha⟩
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [this]
  exact hx.preimage continuous_subtype_val

theorem pv_fibre_residueDegree (w : closedPoints (tScheme p))
    [Finite (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))]
    [@LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    (z : (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    (hz : IsClosed ({z} : Set (((pvSite p).inclusion.map (pvPi p)).fiber w.1))) :
    residueDegree (arrangementStructure (ZMod p))
        (((pvSite p).inclusion.map (pvPi p)).fiberι w.1 z) =
      residueDegree (tStructure p) w.1 *
        residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z := by
  let π := (pvSite p).inclusion.map (pvPi p)
  letI : Algebra (ZMod p) (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1)) :=
    (fieldToResidue (tStructure p) w.1).hom.toAlgebra
  have h1 := residueDegree_comp_specMap (k := ZMod p) (π.fiberToSpecResidueField w.1) z hz
  have h2 : π.fiberToSpecResidueField w.1 ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)
      (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1)))) =
      π.fiberι w.1 ≫ arrangementStructure (ZMod p) := hom_to_spec_zmod_ext _ _
  have h1' : residueDegree (π.fiberι w.1 ≫ arrangementStructure (ZMod p)) z =
      residueDegree (tStructure p) w.1 * residueDegree (π.fiberToSpecResidueField w.1) z := by
    rw [← h2]; exact h1
  have h3 := residueDegree_comp_of_bijective (π.fiberι w.1) (arrangementStructure (ZMod p)) z
    ⟨RingHom.injective _, AlgebraicGeometry.surjective_residueFieldMap_of_surjectiveOnStalks _ z⟩
  rw [← h3, h1']

/-- `π` as an `𝔽_p`-algebra map. -/
def piAlg : tRing p →ₐ[ZMod p] arrangementRing (ZMod p) :=
  { piRingHom p with
    commutes' := fun c => DFunLike.congr_fun (RingHom.ext_zmod ((piRingHom p).comp
      (algebraMap (ZMod p) (tRing p))) (algebraMap (ZMod p) (arrangementRing (ZMod p)))) c }

section Points

variable {n N : ℕ} [NeZero n]

/-- the point `(r, t)` of `X'(𝔽_{p^N})`. -/
def ptAlg (r t : GaloisField p N)
    (h : r * (r - 1) * t * (t - 1) * (r * t - 1) ≠ 0) :
    arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N :=
  (algHomEquiv (ZMod p) (GaloisField p N)).symm ⟨(r, t), h⟩

theorem ptAlg_X0 (r t : GaloisField p N) (h) :
    ptAlg r t h (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (MvPolynomial.X 0)) = r := by
  have := congrArg (fun x => x.1.1) ((algHomEquiv (ZMod p) (GaloisField p N)).apply_symm_apply ⟨(r, t), h⟩)
  simpa [algHomEquiv, ptAlg] using this

theorem ptAlg_X1 (r t : GaloisField p N) (h) :
    ptAlg r t h (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (MvPolynomial.X 1)) = t := by
  have := congrArg (fun x => x.1.2) ((algHomEquiv (ZMod p) (GaloisField p N)).apply_symm_apply ⟨(r, t), h⟩)
  simpa [algHomEquiv, ptAlg] using this

theorem ptAlg_comp_piAlg (r t : GaloisField p N) (h) (hr : r * (r - 1) ≠ 0) :
    (ptAlg r t h).comp (piAlg (p := p)) = (tEvalEquiv (p := p) (GaloisField p N)).symm ⟨r, hr⟩ := by
  apply (tEvalEquiv (p := p) (GaloisField p N)).injective
  apply Subtype.ext
  simp only [tEvalEquiv, Equiv.coe_fn_mk, AlgHom.comp_apply, Equiv.apply_symm_apply]
  exact (congrArg (ptAlg r t h) (piRingHom_X p)).trans (ptAlg_X0 r t h)

theorem ptAlg_comp_piAlg_eq (r t : GaloisField p N) (h) (hr : r * (r - 1) ≠ 0) :
    (piMap p).base (kerPt (ptAlg r t h)).1 = (tPt r hr).1 := by
  have := ptAlg_comp_piAlg r t h hr
  unfold tPt
  rw [← this]
  apply PrimeSpectrum.ext
  exact RingHom.comap_ker _ _

theorem residueDegree_kerPt_ptAlg {n P : ℕ} (hP : P.Prime) [NeZero n]
    (σa : GaloisField p n →ₐ[ZMod p] GaloisField p (n * P)) (b : GaloisField p n)
    (hb : b * (b - 1) ≠ 0)
    (hdeg : residueDegree (tStructure p) (tPt b hb).1 = n)
    (t : GaloisField p (n * P)) (ht : t ∉ Set.range σa)
    (h : σa b * (σa b - 1) * t * (t - 1) * (σa b * t - 1) ≠ 0) :
    residueDegree (arrangementStructure (ZMod p)) (kerPt (ptAlg (σa b) t h)).1 = n * P := by
  classical
  have hr : σa b * (σa b - 1) ≠ 0 := by
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hb
    have hb1 : b - 1 ≠ 0 := right_ne_zero_of_mul hb
    refine mul_ne_zero ((map_ne_zero σa).2 hb0) ?_
    rw [← map_one σa, ← map_sub]
    exact (map_ne_zero σa).2 hb1
  have hn0 : n ≠ 0 := NeZero.ne n
  have hN0 : n * P ≠ 0 := Nat.mul_ne_zero hn0 hP.ne_zero
  set φ := ptAlg (σa b) t h with hφ
  set ε := (tEvalEquiv (p := p) (GaloisField p n)).symm ⟨b, hb⟩ with hε
  have hεX : ε (algebraMap (Polynomial (ZMod p)) (tRing p) Polynomial.X) = b := by
    exact congrArg Subtype.val ((tEvalEquiv (p := p) (GaloisField p n)).apply_symm_apply ⟨b, hb⟩)
  have hσε : σa.comp ε = (tEvalEquiv (p := p) (GaloisField p (n * P))).symm ⟨σa b, hr⟩ := by
    apply (tEvalEquiv (p := p) (GaloisField p (n * P))).injective
    apply Subtype.ext
    simp only [tEvalEquiv, Equiv.coe_fn_mk, AlgHom.comp_apply, Equiv.apply_symm_apply]
    rw [hεX]
  have hcomp : φ.comp (piAlg (p := p)) = σa.comp ε := by
    rw [hσε]; exact ptAlg_comp_piAlg _ t h hr
  have hIy : (RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))).IsMaximal := ker_algHom_isMaximal φ
  have hIw : (RingHom.ker (ε : tRing p →+* GaloisField p n)).IsMaximal := ker_tAlgHom_isMaximal ε
  letI Qy : Field (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) :=
    Ideal.Quotient.field _
  letI Qw : Field (tRing p ⧸ RingHom.ker (ε : tRing p →+* GaloisField p n)) := Ideal.Quotient.field _
  have hy : residueDegree (arrangementStructure (ZMod p)) (kerPt φ).1 =
      Module.finrank (ZMod p) (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) :=
    residueDegree_eq_finrank_quotient _
  have hw : Module.finrank (ZMod p) (tRing p ⧸ RingHom.ker (ε : tRing p →+* GaloisField p n)) = n := by
    refine Eq.trans ?_ hdeg
    rw [residueDegree_tStructure_eq_finrank_quotient]; rfl
  haveI : Finite (tRing p ⧸ RingHom.ker (ε : tRing p →+* GaloisField p n)) :=
    Finite.of_injective _ (RingHom.kerLift_injective (ε : tRing p →+* GaloisField p n))
  haveI : Finite (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) :=
    Finite.of_injective _ (RingHom.kerLift_injective (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P)))
  let lY : (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) →ₐ[ZMod p]
      GaloisField p (n * P) :=
    Ideal.Quotient.liftₐ _ φ (fun a ha => RingHom.mem_ker.1 ha)
  have hle : RingHom.ker (ε : tRing p →+* GaloisField p n) ≤
      (RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))).comap (piAlg (p := p)) := by
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have h1 : φ (piAlg a) = σa (ε a) := congrArg (fun g => g a) hcomp
    have hz : ε a = 0 := RingHom.mem_ker.1 ha
    show φ (piAlg a) = 0
    rw [h1, hz, map_zero]
  let j := Ideal.quotientMapₐ (RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) (piAlg (p := p)) hle
  have hdN : Module.finrank (ZMod p)
      (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) ∣ n * P := by
    have := FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨lY⟩
    rwa [GaloisField.finrank p hN0] at this
  have hnd : n ∣ Module.finrank (ZMod p)
      (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) := by
    have := FiniteField.nonempty_algHom_iff_finrank_dvd.1 ⟨j⟩
    rwa [hw] at this
  have hne : Module.finrank (ZMod p)
      (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) ≠ n := by
    intro heq
    haveI : Module.Finite (ZMod p) (tRing p ⧸ RingHom.ker (ε : tRing p →+* GaloisField p n)) := Module.Finite.of_finite
    haveI : Module.Finite (ZMod p)
      (arrangementRing (ZMod p) ⧸ RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) := Module.Finite.of_finite
    have hinj : Function.Injective j.toLinearMap := fun x y hxy => j.toRingHom.injective hxy
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hw.trans heq.symm)
      (f := j.toLinearMap)).1 hinj
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk (RingHom.ker (φ : arrangementRing (ZMod p) →+* GaloisField p (n * P))) (algebraMap (MvPolynomial (Fin 2) (ZMod p))
      (arrangementRing (ZMod p)) (MvPolynomial.X 1)))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 := congrArg lY hq
    simp only [LinearMap.coe_coe, AlgHom.toLinearMap_apply, j, Ideal.quotient_map_mkₐ] at h1
    apply ht
    refine ⟨ε a, ?_⟩
    calc σa (ε a) = φ (piAlg a) := (congrArg (fun g => g a) hcomp).symm
      _ = φ (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
          (MvPolynomial.X 1)) := h1
      _ = t := ptAlg_X1 _ _ _
  rw [hy]
  obtain ⟨k, hk⟩ := hnd
  rw [hk] at hdN ⊢
  have hkP : k ∣ P := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hn0) hdN
  rcases (Nat.dvd_prime hP).1 hkP with h1 | h1
  · exact absurd (by rw [hk, h1, mul_one]) hne
  · rw [h1]

end Points

open Assembly in
theorem liftChar_inv_apply_eq_conj (χ : MulChar (ZMod p) ℂ) (N : ℕ) (a : GaloisField p N) :
    Assembly.liftChar χ⁻¹ N a = starRingEnd ℂ (Assembly.liftChar χ N a) := by
  classical
  rw [Assembly.liftChar_inv, conj_apply_inv, MulChar.inv_apply']

open Assembly in
theorem frobValue_ptAlg (χ ψ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N) (r t : GaloisField p N) (h)
    (hd : residueDegree (arrangementStructure (ZMod p)) (kerPt (ptAlg r t h)).1 = N) :
    frobValue (pyTuple χ ψ) (kerPt (ptAlg r t h)) =
      Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r) *
        (Assembly.liftChar χ N t * starRingEnd ℂ (Assembly.liftChar χ N (t - 1)) *
          starRingEnd ℂ (Assembly.liftChar χ N (r * t - 1))) := by
  have := prod_liftChar_eq_frobValue_pow (pyTuple χ ψ) hN (ptAlg r t h)
  rw [hd, Nat.div_self hN, pow_one] at this
  rw [← this]
  have hu : (fun i => ptAlg r t h (unitElt p i)) = unitFactor (r, t) := by
    rw [← algHomEquiv_apply_unitElt]
    have : algHomEquiv (ZMod p) (GaloisField p N) (ptAlg r t h) = ⟨(r, t), h⟩ :=
      (algHomEquiv (ZMod p) (GaloisField p N)).apply_symm_apply _
    rw [this]
  have hu' : ∀ i, ptAlg r t h (unitElt p i) = unitFactor (r, t) i := fun i => congrFun hu i
  simp only [Fin.prod_univ_five, hu', unitFactor, pyTuple]
  simp [Matrix.vecHead, Matrix.vecTail, liftChar_inv_apply_eq_conj]
  ring

/-- (auxiliary) the pair of closed points, with `hψ` and `hp` not needed. -/
theorem pv_exists_frobenius_pair_aux (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (w : closedPoints (tScheme p))
    [Finite (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))]
    [@LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)] :
    ∃ (z z' : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
      (y y' : closedPoints (arrangementScheme (ZMod p))),
      y.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1 ∧
      y'.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z'.1 ∧
      residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 =
        residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z'.1 ∧
      frobValue (Assembly.pyTuple χ ψ) y ≠ frobValue (Assembly.pyTuple χ ψ) y' := by
  classical
  set n := residueDegree (tStructure p) w.1 with hn
  obtain ⟨hn1, b, hb, hbw⟩ := exists_tPt_eq_residueDegree w
  haveI : NeZero n := ⟨by omega⟩
  have hb0 : b ≠ 0 := left_ne_zero_of_mul hb
  have hb1 : b ≠ 1 := fun h => right_ne_zero_of_mul hb (by rw [h, sub_self])
  obtain ⟨P, hP, σ, t, t', ht, ht', hne⟩ := exists_frobenius_pair_field χ hχ n hn1 b hb0 hb1
  have hdeg : residueDegree (tStructure p) (tPt b hb).1 = n := by rw [hbw]
  have hr : σ b * (σ b - 1) ≠ 0 := by
    have hb1' : b - 1 ≠ 0 := right_ne_zero_of_mul hb
    refine mul_ne_zero ((map_ne_zero σ).2 hb0) ?_
    rw [← map_one σ, ← map_sub]
    exact (map_ne_zero σ).2 hb1'
  have hcond : ∀ s : GaloisField p (n * P), s ∉ Set.range σ →
      σ b * (σ b - 1) * s * (s - 1) * (σ b * s - 1) ≠ 0 := by
    intro s hs
    have h0 : s ≠ 0 := fun h => hs ⟨0, by rw [h, map_zero]⟩
    have h1 : s - 1 ≠ 0 := fun h => hs ⟨1, by rw [map_one, sub_eq_zero.1 h]⟩
    have h2 : σ b * s - 1 ≠ 0 := fun h => hs ⟨b⁻¹, by
      rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right (sub_eq_zero.1 h)⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr h0) h1) h2
  -- the data attached to a point `s`
  have key : ∀ s : GaloisField p (n * P), s ∉ Set.range σ →
      ∃ (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
        (y : closedPoints (arrangementScheme (ZMod p))),
        y.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1 ∧
        residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 = P ∧
        frobValue (Assembly.pyTuple χ ψ) y =
          Assembly.liftChar ψ (n * P) (σ b) * Assembly.liftChar χ (n * P) (1 - σ b) *
            (Assembly.liftChar χ (n * P) s * starRingEnd ℂ (Assembly.liftChar χ (n * P) (s - 1)) *
              starRingEnd ℂ (Assembly.liftChar χ (n * P) (σ b * s - 1))) := by
    intro s hs
    have h := hcond s hs
    have hd := residueDegree_kerPt_ptAlg hP σ b hb hdeg s hs h
    have hbase : (piMap p).base (kerPt (ptAlg (σ b) s h)).1 = w.1 := by
      have e : tPt (σ b) hr = tPt b hb := tPt_map σ.toRingHom b hb hr
      rw [ptAlg_comp_piAlg_eq (σ b) s h hr, e, hbw]
    obtain ⟨z, hz, hzy⟩ := exists_fibre_closedPoint ((pvSite p).inclusion.map (pvPi p))
      (kerPt (ptAlg (σ b) s h)).1 (kerPt (ptAlg (σ b) s h)).2 w.1 hbase
    refine ⟨⟨z, hz⟩, kerPt (ptAlg (σ b) s h), hzy.symm, ?_,
      frobValue_ptAlg χ ψ (by have := hP.pos; have := hn1; nlinarith) (σ b) s h hd⟩
    have h1 := pv_fibre_residueDegree w z hz
    rw [hzy, hd] at h1
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) h1).symm
  obtain ⟨z, y, hzy, hzd, hzv⟩ := key t ht
  obtain ⟨z', y', hzy', hzd', hzv'⟩ := key t' ht'
  refine ⟨z, z', y, y', hzy, hzy', hzd.trans hzd'.symm, ?_⟩
  rw [hzv, hzv']
  have hc : Assembly.liftChar ψ (n * P) (σ b) * Assembly.liftChar χ (n * P) (1 - σ b) ≠ 0 := by
    have hσ0 : σ b ≠ 0 := (map_ne_zero σ).2 hb0
    have hσ1 : 1 - σ b ≠ 0 := by
      intro h; apply hb1; apply σ.toRingHom.injective
      show σ b = σ 1
      rw [map_one]; exact (sub_eq_zero.1 h).symm
    have e1 : ‖Assembly.liftChar ψ (n * P) (σ b)‖ = 1 := norm_apply_eq_one hσ0
    have e2 : ‖Assembly.liftChar χ (n * P) (1 - σ b)‖ = 1 := norm_apply_eq_one hσ1
    refine mul_ne_zero (norm_ne_zero_iff.1 (by rw [e1]; norm_num))
      (norm_ne_zero_iff.1 (by rw [e2]; norm_num))
  exact fun h => hne (mul_left_cancel₀ hc h)

/-- (nonconstancy of the Kummer Frobenius values along the fibre) There are two closed points
`z, z'` of the fibre `Y = π⁻¹(w)` of the same degree over `κ(w)` whose images `y, y'` in `X'` have
different Frobenius values `frobValue (pyTuple χ ψ)`.  Proof sketch: with `b = r(w) ∈ κ(w) ∖ {0,1}`
and `m` large, the values at the degree-`m` points `t ∈ κ_m ∖ {0, 1, 1/b}` are
`c · χ(N t) χ̄(N (t-1)) χ̄(N (b t - 1))` with `c = ψ(N b) χ(N (1-b))` independent of `t`; since
`χ ∘ N` is non-trivial the function `t ↦ χ(N (t/((t-1)(bt-1))))` is non-constant for `m` large
(Weil bound for the Jacobi-type sum, or an elementary counting argument). -/
theorem pv_exists_frobenius_pair (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (w : closedPoints (tScheme p))
    [ConnectedSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [Finite (IsLocalRing.ResidueField (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))]
    [@LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)] :
    ∃ (z z' : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
      (y y' : closedPoints (arrangementScheme (ZMod p))),
      y.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1 ∧
      y'.1 = (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z'.1 ∧
      residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 =
        residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z'.1 ∧
      frobValue (Assembly.pyTuple χ ψ) y ≠ frobValue (Assembly.pyTuple χ ψ) y' :=
  pv_exists_frobenius_pair_aux χ ψ hχ w

end FibreFrobenius

/-- (nontrivial geometric monodromy) For `w` closed in `T'`, a geometric point `x` of the fibre
`Y = π⁻¹(w)` and an isomorphism `t` of fibre functors (`x_X' ≅ f(x)`), the restricted Kummer character
`pvFibreRep = ρ ∘ φ_t ∘ (fiberι)_*` is nontrivial on the geometric fundamental group
`ker (π₁(Y, x) → π₁(κ(w)))`.  Proof sketch: `ρ` is the Kummer product character (Chebotarev from
`hFrob`+`hpow`: it has finite image and its Frobenius values are those of `frobValue (pyTuple χ ψ)`),
and `exists_geometric_kummer_ne_one` (`FibreCohomology.lean`) / `exists_kernel_productChar_ne_one`
(`FibreGlue.lean`) give the kernel element (monodromy `χ` at `w = 0`). -/
theorem pv_exists_geometric_ne_one (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (w : closedPoints (tScheme p))
    [ConnectedSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    (x : GeometricPoint (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    (t : finiteEtaleFiberFunctor (xBase p) ≅
      finiteEtaleFiberFunctor (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1))) :
    ∃ γ : EtaleFundamentalGroup (((pvSite p).inclusion.map (pvPi p)).fiber w.1) x,
      etaleFundamentalGroupMap (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) x γ = 1 ∧
      pvFibreRep (ρ := ρ) w x t γ ≠ 1 := by
  classical
  haveI hfin : Finite (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1)) :=
    finite_residueField (tStructure p) w.1 w.2
  haveI hlf : @LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((tScheme p).fromSpecResidueField w.1)))
  by_contra hcon
  push Not at hcon
  obtain ⟨z, z', y, y', hy, hy', hdeg, hne⟩ := pv_exists_frobenius_pair hp χ ψ hχ hψ w
  have hk := etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_of_residueDegree_eq
    (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) x z z' hdeg
  have hker : etaleFundamentalGroupMap
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) x
      (geometricFrobeniusFamily (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
        x z *
      (geometricFrobeniusFamily (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
        x z')⁻¹) = 1 := by
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.2 hk
  have h1 := hcon _ hker
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  apply hne
  rw [← pv_fibreRep_frobenius_value χ ψ ι hFrob w x t z y hy,
    ← pv_fibreRep_frobenius_value χ ψ ι hFrob w x t z' y' hy', h1]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 200000 in
/-- (closed-point stalks) For `r = 0, 2` the rational stalk of `R^r π_! 𝓛` vanishes at every
closed point `w` of `T'`: instantiate `subsingleton_rationalStalk_higherDirectImageShriek_zero/_two`
(`FibreSheafLeray.lean`, here in the isogeny form of `IsogenyStalk.lean`) for the fibre
`𝔸¹ ∖ {0,1,1/r}` (`pv_fibre_geometry`), and for `r = 2` a `γ ∈ ker(π₁(fibre) → π₁(κ(w)))`
with `ρ γ ≠ 1` (`pv_exists_geometric_ne_one`). -/
theorem pv_rationalStalk_zero_two (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (hℓ : ℓ ≠ p)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (r : ℕ) (hr : r = 0 ∨ r = 2) (w : closedPoints (tScheme p)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft (pvSite p) (pvT p) ℓ
      (LAdicSheaf.higherDirectImageShriek (pvSite p) ℓ (pvPi p) (pvComp p) (pvL p ℓ ρ hρ) r)
      (Stacks.Frobenius.geometricPointAt (tScheme p) w.1)) := by
  classical
  obtain ⟨hconn, haff, hsm, hgc⟩ := pv_fibre_geometry (p := p) w
  haveI := hconn
  haveI := haff
  haveI := hsm
  haveI hfin : Finite ((tScheme p).residueField w.1) := finite_residueField (tStructure p) w.1 w.2
  letI : Fintype ((tScheme p).residueField w.1) := Fintype.ofFinite _
  haveI : CharP ((tScheme p).residueField w.1) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w.1).hom.injective p
  have hcard : Fintype.card ((tScheme p).residueField w.1) =
      p ^ residueDegree (tStructure p) w.1 := by
    letI : Algebra (ZMod p) ((tScheme p).residueField w.1) :=
      (fieldToResidue (tStructure p) w.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := (tScheme p).residueField w.1)
    rw [ZMod.card] at this
    convert this using 2
    rfl
  haveI hyc : IsClosedImmersion ((tScheme p).fromSpecResidueField w.1) :=
    isClosed_singleton_iff_isClosedImmersion.mp w.2
  have h1 : (pvSite p).Contains (Spec (.of ((tScheme p).residueField w.1))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((tScheme p).fromSpecResidueField w.1) (pvT p).property
  have hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) h1
  haveI : IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
    have : CompactSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  haveI : IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((tScheme p).fromSpecResidueField w.1)))
  set Y := ((pvSite p).inclusion.map (pvPi p)).fiber w.1 with hY
  haveI : Nonempty Y := hconn.toNonempty
  let x : GeometricPoint Y := Y.algClosedPoint (Classical.arbitrary _)
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace
    (arrangementScheme (ZMod p)) (xBase p)
    (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1))
  let τ := pvFibreRep (ρ := ρ) w x t
  have hτ : Continuous τ :=
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous).comp
      (etaleFundamentalGroupMap (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) x).continuous
  let f : (pvSite p).obj Y hB ⟶ pvX p :=
    ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1)
  have s0 : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (pvL p ℓ ρ hρ)
      (LAdicSheaf.representationSheaf (pvSite p) (pvX p) (x.map f.hom)
        (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
        (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)) :=
    exists_basePoint_representationSheaf_isogeny (pvSite p) (pvX p) t ρ hρ
  have s1 := exists_inverseImage_representationSheaf_isogeny (ℓ := ℓ) (pvSite p) f x
    (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)
  have hG : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ))
      (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) :=
    (s0.inverseImage f).trans s1
  rcases hr with rfl | rfl
  · exact subsingleton_rationalStalk_higherDirectImageShriek_zero_of_isogenous ℓ (pvX p) (pvT p)
      (pvPi p) (pvComp p) (tStructure p) w hB (AlgebraicClosure ((tScheme p).residueField w.1)) p
      (residueDegree (tStructure p) w.1) hcard _ x τ hτ hG
  · obtain ⟨γ, hγ, hne⟩ := pv_exists_geometric_ne_one hp χ ψ hχ hψ ι hdiv hpow hFrob w x t
    haveI := hgc (AlgebraicClosure ((tScheme p).residueField w.1))
    exact subsingleton_rationalStalk_higherDirectImageShriek_two_of_isogenous ℓ (pvX p) (pvT p)
      (pvPi p) (pvComp p) (tStructure p) w hB (AlgebraicClosure ((tScheme p).residueField w.1)) p
      (residueDegree (tStructure p) w.1) hcard _ hℓ x τ hτ γ hγ hne hG

/-- (fibre dimension) For `r ≥ 3` the rational stalk of `R^r π_! 𝓛` at every closed point of `T'`
vanishes: by proper base change it is `H^r_c` of the fibre curve (`piMap` has fibres of dimension `1`,
`topologicalKrullDim_fiber_le_one`), and `H^r_c = 0` for `r ≥ 3` on a curve
(`subsingleton_geometricCohomology_of_dim_le_one`).  (An integral `IsZero` statement is not needed:
the Leray lemma only uses `ℓ^N`-torsion.) -/
theorem pv_rationalStalk_ge_three (hℓ : ℓ ≠ p) (r : ℕ) (hr : 3 ≤ r) (w : closedPoints (tScheme p)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft (pvSite p) (pvT p) ℓ
      (LAdicSheaf.higherDirectImageShriek (pvSite p) ℓ (pvPi p) (pvComp p) (pvL p ℓ ρ hρ) r)
      (Stacks.Frobenius.geometricPointAt (tScheme p) w.1)) := by
  classical
  have hyc : IsClosedImmersion ((tScheme p).fromSpecResidueField w.1) :=
    isClosed_singleton_iff_isClosedImmersion.mp w.2
  have h1 : (pvSite p).Contains (Spec (.of ((pvT p).1.residueField w.1))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((tScheme p).fromSpecResidueField w.1) (pvT p).property
  have hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) h1
  haveI : Finite ((pvT p).1.residueField w.1) := finite_residueField (tStructure p) w.1 w.2
  letI : Fintype ((pvT p).1.residueField w.1) := Fintype.ofFinite _
  haveI : CharP ((pvT p).1.residueField w.1) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w.1).hom.injective p
  obtain ⟨n, -, hcard⟩ := FiniteField.card ((pvT p).1.residueField w.1) p
  haveI : IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
    have : CompactSpace (((pvSite p).inclusion.map (pvPi p)).fiber w.1) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  haveI : IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((tScheme p).fromSpecResidueField w.1)))
  have hdim := topologicalKrullDim_fiber_le_one p (piRingHom p) (piRingHom_X p) w.1
  have h0 : ∀ jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)),
      Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw (AlgebraicClosure ((pvT p).1.residueField w.1))
          (LAdicSheaf.inverseImage
            (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
              (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) r) := by
    intro jw
    exact DirichletWeylBound.CharSum.PV.subsingleton_geometricCohomology_of_dim_le_one
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw
      (AlgebraicClosure ((pvT p).1.residueField w.1)) p n hcard hℓ
      (LAdicSheaf.inverseImage
            (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
              (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ))
      hdim r (by exact_mod_cast hr)
  exact DirichletWeylBound.CharSum.subsingleton_rationalStalk_higherDirectImageShriek (k := ZMod p)
    (B := pvSite p) ℓ (pvX p) (pvT p) (pvPi p) (pvComp p) (tStructure p) w hB
    (AlgebraicClosure ((pvT p).1.residueField w.1)) p n hcard _ r h0

/-- **Uniform torsion form** of `pv_higher_ne_one_zero`, the hypothesis of the Leray
lemma: there is `N` with `ℓ^N • 𝟙 = 0` on every level of the tower of `R^r π_! 𝓛`, `r ≠ 1`. -/
theorem pv_higher_ne_one_torsion (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (hℓ : ℓ ≠ p)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y) :
    ∀ r : ℕ, r ≠ 1 → ∃ N : ℕ, ∀ m : ℕᵒᵖ,
      ((ℓ ^ N : ℤ_[ℓ]) • 𝟙 ((LAdicSheaf.padicTower (pvSite p) (pvT p) ℓ
        (LAdicSheaf.higherDirectImageShriek (pvSite p) ℓ (pvPi p) (pvComp p)
          (pvL p ℓ ρ hρ) r)).obj m) = 0) := by
  intro r hr
  refine LAdicSheaf.exists_pow_smul_id_eq_zero_of_rationalStalk_closedPoints (B := pvSite p)
    (W := pvT p) _ fun w => ?_
  rcases (by omega : r = 0 ∨ r = 2 ∨ 3 ≤ r) with h | h | h
  · exact pv_rationalStalk_zero_two hp χ ψ hχ hψ ι hdiv hℓ hpow hFrob r (Or.inl h) w
  · exact pv_rationalStalk_zero_two hp χ ψ hχ hψ ι hdiv hℓ hpow hFrob r (Or.inr h) w
  · exact pv_rationalStalk_ge_three hℓ r h w

/-- A compactification of `X' → T' → Spec 𝔽_p` (Nagata, as `pvComp`). -/
def pvCompU : CompactificationOf
    (Over.mk ((pvSite p).inclusion.map (pvPi p) ≫ tStructure p)) :=
  have hc : CompactSpace (Spec (.of (ZMod p))) := inferInstance
  have hq : QuasiSeparatedSpace (Spec (.of (ZMod p))) := inferInstance
  have : IsCofiltered (CompactificationOf
      (Over.mk ((pvSite p).inclusion.map (pvPi p) ≫ tStructure p))) :=
    @isCofiltered_compactificationOf _ _ ((pvSite p).inclusion.map (pvPi p) ≫ tStructure p)
      hc hq inferInstance inferInstance inferInstance
  Classical.choice IsCofiltered.nonempty

/-- Independence of the compactification, for two (equal) structure morphisms to `Spec 𝔽_p`. -/
theorem pv_rational_equiv_of_eq (f₁ f₂ : (pvX p).1 ⟶ Spec (.of (ZMod p)))
    [LocallyOfFiniteType f₁] [QuasiCompact f₁] [IsSeparated f₁]
    [LocallyOfFiniteType f₂] [QuasiCompact f₂] [IsSeparated f₂] (h : f₁ = f₂)
    (j₁ : CompactificationOf (Over.mk f₁)) (j₂ : CompactificationOf (Over.mk f₂))
    (F : LAdicSheaf (pvSite p) (pvX p) ℓ) (i : ℤ) :
    Nonempty (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) (pvX p) ℓ
        f₁ j₁ (AlgebraicClosure (ZMod p)) F i ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) (pvX p) ℓ
        f₂ j₂ (AlgebraicClosure (ZMod p)) F i) := by
  subst h
  have hc : CompactSpace (Spec (.of (ZMod p))) := inferInstance
  have hq : QuasiSeparatedSpace (Spec (.of (ZMod p))) := inferInstance
  have : IsCofiltered (CompactificationOf (Over.mk f₁)) :=
    @isCofiltered_compactificationOf _ _ f₁ hc hq inferInstance inferInstance inferInstance
  let a := @LAdicSheaf.rationalGeometricCompactlySupportedCohomologyHomIso (pvSite p) ℓ _ (by infer_instance)
    (by infer_instance) (by infer_instance) (pvX p) (by infer_instance) (ZMod p) _ f₁
    _ _ (IsCofiltered.minToLeft j₁ j₂) (AlgebraicClosure (ZMod p)) _ _ F i
  let b := @LAdicSheaf.rationalGeometricCompactlySupportedCohomologyHomIso (pvSite p) ℓ _ (by infer_instance)
    (by infer_instance) (by infer_instance) (pvX p) (by infer_instance) (ZMod p) _ f₁
    _ _ (IsCofiltered.minToRight j₁ j₂) (AlgebraicClosure (ZMod p)) _ _ F i
  exact ⟨(a.symm ≪≫ b).toLinearEquiv⟩

/-- Compactification independence: `H^i_c(X', 𝓛)` computed with `xComp` agrees with the one computed
with an arbitrary compactification `jU` of `X' → T' → Spec 𝔽_p`. -/
theorem pvA_equiv_comp
    (jU : CompactificationOf (Over.mk ((pvSite p).inclusion.map (pvPi p) ≫ tStructure p)))
    (i : ℤ) :
    Nonempty (pvA p ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) (pvX p) ℓ
        ((pvSite p).inclusion.map (pvPi p) ≫ tStructure p) jU (AlgebraicClosure (ZMod p))
        (pvL p ℓ ρ hρ) i) := by
  refine pv_rational_equiv_of_eq (p := p) _ _ ?_ _ jU _ i
  show arrangementStructure (ZMod p) = piMap p ≫ tStructure p
  rw [arrangementStructure, piMap, tStructure, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

/-- (I3–) **Leray** for `π : X' → T'`: `R⁰π_! 𝓛 = R²π_! 𝓛 = 0` gives
`H^i_c(X', 𝓛) ≃ H^{i-1}_c(T', R¹π_! 𝓛)`, from `LAdicSheaf.lerayGradedTowerIso`. -/
theorem pv_leray (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) (i : ℤ) : Nonempty (pvA p ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] pvB p ℓ ρ hρ (i - 1)) := by
  obtain ⟨e₁⟩ := pvA_equiv_comp (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) (pvCompU (p := p)) i
  obtain ⟨e₂⟩ := @LAdicSheaf.nonempty_rational_leray_one_row_of_torsion (pvSite p) ℓ _ (by infer_instance)
    (by infer_instance) (by infer_instance) (pvX p) (pvT p) (by infer_instance) (by infer_instance)
    (pvPi p) (by infer_instance) (by infer_instance) (by infer_instance) (pvComp p) (ZMod p) _ _
    (tStructure p) (by infer_instance) (by infer_instance) (by infer_instance) (tComp p)
    (pvCompU (p := p)) (AlgebraicClosure (ZMod p)) _ _ p 1 _ _ (card_zmod_eq p) _ hℓ (pvL p ℓ ρ hρ)
    (pv_higher_ne_one_torsion (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hℓ hpow hFrob) i
  exact ⟨e₁.trans e₂⟩

/-- Site independence: `H^i_c(X', 𝓛)` computed in `xSite p` and in `pvSite p` agree
(`CompactificationIndependence`, independence of the big étale site). -/
theorem cohH_equiv_pvA (i : ℤ) : Nonempty (cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] pvA p ℓ ρ hρ i) :=
  ⟨LinearEquiv.refl _ _⟩

/-- `H^i_c(T', R¹π_! 𝓛) = 0` for `i < 0`. -/
theorem pvB_neg (i : ℤ) (hi : i < 0) : Subsingleton (pvB p ℓ ρ hρ i) := by
  have h := LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg (pvSite p)
    (pvT p) ℓ (tStructure p) (tComp p) (AlgebraicClosure (ZMod p)) (pvF p ℓ ρ hρ) i hi
  exact (ModuleCat.isZero_iff_subsingleton).1 h

/-- The base change `T'_K` of `T' = 𝔸¹ ∖ {0,1}` to a field `K` is not universally closed over `K`
(valuative criterion with `R = K⟦s⟧`, `x ↦ s`). -/
theorem not_universallyClosed_pullback_tStructure (K : Type) [Field K] [Algebra (ZMod p) K] :
    ¬ UniversallyClosed (Limits.pullback.snd (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) K)) := by
  intro hUC
  have hex : ValuativeCriterion.Existence (Limits.pullback.snd (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) K)) := by
    have := hUC
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  let R := PowerSeries K
  let L := FractionRing R
  let c : K →+* L := (algebraMap R L).comp (algebraMap K R)
  let s : L := algebraMap R L PowerSeries.X
  let g : Polynomial (ZMod p) →+* L := Polynomial.eval₂RingHom (c.comp (algebraMap (ZMod p) K)) s
  have hs0 : s ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero ((IsFractionRing.injective R L) (by simpa [s] using h))
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' : algebraMap R L (PowerSeries.X - 1) = algebraMap R L 0 := by
      simpa [s, sub_eq_zero] using h
    have := congrArg PowerSeries.constantCoeff (IsFractionRing.injective R L h')
    simp at this
  have hunit : IsUnit (g ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1))) := by
    simp only [g, map_mul, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    exact (mul_ne_zero hs0 hs1).isUnit
  let φ : tRing p →+* L := IsLocalization.Away.lift
    ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)) hunit
  have hφ : φ.comp (algebraMap (Polynomial (ZMod p)) (tRing p)) = g :=
    IsLocalization.lift_comp _
  have hcond : Spec.map (CommRingCat.ofHom φ) ≫ tStructure p =
      Spec.map (CommRingCat.ofHom c) ≫
        Stacks.Frobenius.specAlgebraMap (ZMod p) K := by
    rw [tStructure, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext_zmod _ _
  let i₁ : Spec (.of L) ⟶ Limits.pullback (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) K) :=
    Limits.pullback.lift (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom c)) hcond
  let sq : ValuativeCommSq (Limits.pullback.snd (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) K)) :=
    { R := R, K := L, i₁ := i₁
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap K R))
      commSq := ⟨by
        simp only [i₁, Limits.pullback.lift_snd]
        rw [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨⟨l, hl1, hl2⟩⟩ := hex sq
  let ψ : tRing p →+* R := (Spec.preimage (l ≫ Limits.pullback.fst _ _)).hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) = l ≫ Limits.pullback.fst _ _ :=
    Spec.map_preimage _
  have h1 : Spec.map (CommRingCat.ofHom ((algebraMap R L).comp ψ)) =
      Spec.map (CommRingCat.ofHom φ) := by
    have e : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ l ≫ Limits.pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom φ) := by
      rw [← Category.assoc, hl1]
      exact Limits.pullback.lift_fst _ _ _
    rw [← e, ← hψ, ← Spec.map_comp]
    rfl
  have h2 : (algebraMap R L).comp ψ = φ := by
    have := Spec.map_injective h1
    exact congrArg CommRingCat.Hom.hom this
  have h3 : ψ (algebraMap (Polynomial (ZMod p)) (tRing p) Polynomial.X) = PowerSeries.X := by
    apply IsFractionRing.injective R L
    have := congrArg (fun F => F (algebraMap (Polynomial (ZMod p)) (tRing p) Polynomial.X)) h2
    simp only [RingHom.comp_apply] at this
    rw [this]
    have := congrArg (fun F => F (Polynomial.X : Polynomial (ZMod p))) hφ
    simpa [g, s] using this
  have hU := (IsLocalization.Away.algebraMap_isUnit (S := tRing p)
    ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)))
  have hU2 := hU.map ψ
  simp only [map_mul, map_sub, map_one, h3] at hU2
  have hX : IsUnit (PowerSeries.X : PowerSeries K) := isUnit_of_mul_isUnit_left hU2
  rw [PowerSeries.isUnit_iff_constantCoeff] at hX
  simp at hX

/-- `dim T' = 1`: `T'` is an open subscheme of `𝔸¹_{𝔽_p}` (sorried; Krull dimension of the
localization `𝔽_p[r][1/(r(r-1))]` of the PID `𝔽_p[r]` at a nonzero element). -/
theorem topologicalKrullDim_tScheme (p : ℕ) [Fact p.Prime] : topologicalKrullDim (tScheme p) = 1 := by
  change topologicalKrullDim (PrimeSpectrum (tRing p)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have hne : ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p))
  rw [AlgebraicGeometry.ringKrullDim_localization_away_eq (ZMod p) (Polynomial (ZMod p)) hne,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- `H^i_c(T', R¹π_! 𝓛) = 0` for `i ≥ 3` (cohomological dimension of a curve; needs `ℓ ≠ p`). -/
theorem pvB_high (hℓ : ℓ ≠ p) (i : ℤ) (hi : 3 ≤ i) : Subsingleton (pvB p ℓ ρ hρ i) := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  have := (LAdicSheaf.traceFormula (pvSite p) (pvT p) ℓ (tStructure p) (tComp p)
    (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ (pvF p ℓ ρ hρ)).2.1 i hne
  obtain ⟨h0, d, hd, hid⟩ := this
  have h2 := topologicalKrullDim_tScheme p
  have hd2 : (d : ℕ) = 1 := by
    have : ((d : ℕ) : WithBot ℕ∞) = 1 := hd.symm.trans h2
    exact_mod_cast this
  subst hd2
  omega

/-- (I2) The excision pieces for a dense open `U_g ⊆ T'` on which `F` is lisse and its finite closed
complement `Z`: `C i = H^i_c(U_g, G_κ)`, `Z i = H^i_c(Z, F|_Z)`, the maps `ext`, `res` and exactness
(level-wise `exact_compactSupportSheafCohomology_openClosed` plus passage to the rational limit), together
with the vanishing `Z i = 0` for `i ≥ 1` and `C 2 = 0` (geometric coinvariants/). -/
structure PVExcision (ℓ : ℕ) [Fact ℓ.Prime] (B : ℤ → ModuleCat.{1} ℚ_[ℓ]) where
  C : ℤ → ModuleCat.{1} ℚ_[ℓ]
  Z : ℤ → ModuleCat.{1} ℚ_[ℓ]
  ext : ∀ i, C i ⟶ B i
  res : ∀ i, B i ⟶ Z i
  exact : ∀ i, Function.Exact (ext i).hom (res i).hom
  Z_pos : ∀ i, 1 ≤ i → Subsingleton (Z i)
  C_two : Subsingleton (C 2)

/-- Geometric data for the excision: a dense open `U ⊆ T'` on which `F = R¹π_! 𝓛` is lisse, with
finite (discrete) closed complement `Z`, as objects and morphisms of the site `pvSite p`. -/
structure PVOpenClosed (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) where
  U : (pvSite p).Scheme
  Z : (pvSite p).Scheme
  jU : U ⟶ pvT p
  iZ : Z ⟶ pvT p
  noethU : IsNoetherian U.1
  noethZ : IsNoetherian Z.1
  isOpen : IsOpenImmersion ((pvSite p).inclusion.map jU)
  isClosed : IsClosedImmersion ((pvSite p).inclusion.map iZ)
  qc : QuasiCompact ((pvSite p).inclusion.map jU ≫ tStructure p)
  hij : Set.range ((pvSite p).inclusion.map jU).base =
    (Set.range ((pvSite p).inclusion.map iZ).base)ᶜ
  /-- `Z` is a finite discrete set of closed points. -/
  finiteZ : Finite Z.1.carrier
  discreteZ : DiscreteTopology Z.1.carrier
  /-- `U` is connected. -/
  connU : ConnectedSpace U.1
  /-- `U → Spec 𝔽_p` is smooth of relative dimension one (`U` is an open of `𝔸¹`). -/
  smoothU : SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jU ≫ tStructure p)
  /-- `U` is geometrically connected. -/
  geomConnU : ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jU ≫ tStructure p)
    (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
  /-- A geometric point of `U`. -/
  x : GeometricPoint U.1
  /-- The rank-one `ℓ`-adic character `κ` times the rank-two representation `ρ_G` of `π₁(U, x)`
  describing `F|_U`. -/
  σ : EtaleFundamentalGroup U.1 x →* GL (Fin 2) ℚ_[ℓ]
  hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ)
  /-- (V3) no line is stable under the geometric fundamental group `ker (π₁(U) → Gal)`; twisting by
  the character `κ` does not change stable lines. -/
  hirr : ∀ L : Submodule ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]), Module.finrank ℚ_[ℓ] L = 1 →
    haveI := connU
    ∃ h ∈ (etaleFundamentalGroupMap (show U.1 ⟶ Spec (.of (ZMod p)) from
      (pvSite p).inclusion.map jU ≫ tStructure p) x).toMonoidHom.ker,
      ∃ w ∈ L, matrixRepresentation σ h w ∉ L
  /-- `F|_U` is isogenous to the lisse sheaf attached to `σ` (an isogeny is all that
  `exists_representationSheaf_isogeny_of_isLisse` provides; it suffices for rational cohomology). -/
  ident : ∃ (φ : LAdicSheaf.inverseImage jU (pvF p ℓ ρ hρ) ⟶
      (restrictScalarsRepCoefficientSheaf (pvSite p) U x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) U x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
      LAdicSheaf.inverseImage jU (pvF p ℓ ρ hρ)) (N : ℕ),
    φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _

attribute [instance] PVOpenClosed.noethU PVOpenClosed.noethZ PVOpenClosed.isOpen
  PVOpenClosed.isClosed PVOpenClosed.qc

variable (D : PVOpenClosed p ℓ ρ hρ)

/-- `H^i_c(U, F|_U)` for the excision data. -/
abbrev PVOpenClosed.C (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) D.U ℓ
    ((pvSite p).inclusion.map D.jU ≫ tStructure p) ((tComp p).restrictOpen ((pvSite p).inclusion.map D.jU))
    (AlgebraicClosure (ZMod p)) (LAdicSheaf.inverseImage D.jU (pvF p ℓ ρ hρ)) i

/-- `H^i_c(Z, F|_Z)` for the excision data. -/
abbrev PVOpenClosed.Zc (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (pvSite p) D.Z ℓ
    ((pvSite p).inclusion.map D.iZ ≫ tStructure p)
    ((tComp p).restrictClosed ((pvSite p).inclusion.map D.iZ))
    (AlgebraicClosure (ZMod p)) (LAdicSheaf.inverseImage D.iZ (pvF p ℓ ρ hρ)) i

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 200000 in
open Stacks.EtaleCohomology in
/-- Generic form of `PVOpenClosed.hfin`: for `F` an `ℓ`-adic sheaf on a Noetherian `X` separated of
finite type over a finite field, and a quasi-compact open `U` with closed complement `Z`, the groups
`H^i_c(X_k̄, j_{U!}(F_n|_U))` are finite. -/
theorem finite_compactSupport_openPart_padicTower (B : BigEtaleSite.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓp : ℓ ≠ p) (X : B.Scheme) [AlgebraicGeometry.IsNoetherian X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (F : LAdicSheaf B X ℓ)
    {U Z : B.Scheme} [CompactSpace U.obj] (jU : U ⟶ X) (iZ : Z ⟶ X)
    [IsOpenImmersion (B.inclusion.map jU)] [IsClosedImmersion (B.inclusion.map iZ)]
    (hij : Set.range (B.inclusion.map jU).base = (Set.range (B.inclusion.map iZ).base)ᶜ)
    (i : ℤ) (n : ℕᵒᵖ) :
    Finite ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      ((etaleModuleOpenPart ℤ_[ℓ] (B.inclusion.map jU)).obj
        ((LAdicSheaf.padicTower B X ℓ F).obj n))) := by
  classical
  have hG : IsBigSiteConstructibleEtaleModule B X ℤ_[ℓ] ((LAdicSheaf.padicTower B X ℓ F).obj n) :=
    LAdicSheaf.isConstructibleEtaleModule_padicTower F n.unop
  have hGU : IsBigSiteConstructibleEtaleModule B U ℤ_[ℓ]
      ((etaleModuleRestriction ℤ_[ℓ] (B.inclusion.map jU)).obj
        ((LAdicSheaf.padicTower B X ℓ F).obj n)) := by
    have h1 := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf ℤ_[ℓ] B
      X.property _).2 hG
    have h2 := isConstructibleEtaleModule_etaleModuleRestriction ℤ_[ℓ]
      (B.inclusion.map jU) _ h1
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf ℤ_[ℓ] B
      U.property _).1 h2
  have : QuasiSeparatedSpace X.obj :=
    @IsLocallyNoetherian.quasiSeparatedSpace X.1
      (@AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian X.1 ‹_›)
  have hext := isConstructibleEtaleModule_extensionByZero B ℤ_[ℓ] jU iZ hij hGU
  refine LAdicSheaf.torsionCompactSupportFinitenessInput B ℓ k kbar p q hcard hℓp X f j _ hext
    ⟨n.unop + 1, ?_⟩ i
  have h := LAdicSheaf.padicTower_annihilated B X ℓ F n.unop
  have := (etaleModuleOpenPart ℤ_[ℓ] (B.inclusion.map jU)).map_nsmul
    (f := 𝟙 ((LAdicSheaf.padicTower B X ℓ F).obj n)) (n := ℓ ^ (n.unop + 1))
  have e : ℓ ^ (n.unop + 1) • 𝟙 ((LAdicSheaf.padicTower B X ℓ F).obj n) = 0 := h
  rw [e, Functor.map_zero, (etaleModuleOpenPart ℤ_[ℓ] (B.inclusion.map jU)).map_id] at this
  exact this.symm

/-- The `H^i_c(T'_{k̄}, j_{U!}(F|_U)_n)` are finite (finiteness of compactly supported cohomology of
constructible torsion sheaves, `finite_compactSupportSheafCohomology_zmod_of_isConstructible`). -/
theorem PVOpenClosed.hfin (hℓ : ℓ ≠ p) (i : ℤ) (n : ℕᵒᵖ) :
    Finite ((compactSupportSheafCohomology ℤ_[ℓ] (tStructure p) (tComp p)
      (AlgebraicClosure (ZMod p)) i).obj
      ((etaleModuleOpenPart ℤ_[ℓ] ((pvSite p).inclusion.map D.jU)).obj
        ((LAdicSheaf.padicTower (pvSite p) (pvT p) ℓ (pvF p ℓ ρ hρ)).obj n))) := by
  have := D.noethU
  have : CompactSpace D.U.obj := inferInstance
  exact finite_compactSupport_openPart_padicTower (pvSite p) ℓ (AlgebraicClosure (ZMod p)) p 1
    (card_zmod_eq p) hℓ (pvT p) (tStructure p) (tComp p) (pvF p ℓ ρ hρ) D.jU D.iZ D.hij i n

/-- `H^i_c(Z, F|_Z) = 0` for `i ≥ 1` (`Z` finite discrete; `Z` has Krull dimension `0`, so this is
the dimension bound of the trace formula, which needs `ℓ ≠ p`). -/
theorem PVOpenClosed.Z_pos (hℓ : ℓ ≠ p) (i : ℤ) (hi : 1 ≤ i) : Subsingleton (D.Zc i) := by
  haveI := D.discreteZ
  haveI : LocallyOfFiniteType ((pvSite p).inclusion.map D.iZ) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp
      ((IsClosedImmersion.iff_isFinite_and_mono _).mp D.isClosed).1).2
  haveI : LocallyOfFiniteType ((pvSite p).inclusion.map D.iZ ≫ tStructure p) := inferInstance
  exact DirichletWeylBound.CharSum.PV.subsingleton_geometricCohomology_of_dim_le_zero (pvSite p) D.Z ℓ
    ((pvSite p).inclusion.map D.iZ ≫ tStructure p) ((tComp p).restrictClosed ((pvSite p).inclusion.map D.iZ))
    (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ
    (LAdicSheaf.inverseImage D.iZ (pvF p ℓ ρ hρ))
    (topologicalKrullDim_zero_of_discreteTopology _) i hi

/-- `H^2_c(U, F|_U) = 0` (coinvariants). -/
theorem PVOpenClosed.C_two (hℓ : ℓ ≠ p) : Subsingleton (D.C 2) := by
  haveI := D.connU
  haveI := D.smoothU
  haveI := D.geomConnU
  obtain ⟨φ, ψ, N, h₁, h₂⟩ := D.ident
  have h := LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_two_of_no_stable_line
    (pvSite p) D.U ℓ (ZMod p) ((pvSite p).inclusion.map D.jU ≫ tStructure p)
    ((tComp p).restrictOpen ((pvSite p).inclusion.map D.jU)) (AlgebraicClosure (ZMod p)) p 1
    (card_zmod_eq p) hℓ D.x ℚ_[ℓ] (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) D.σ D.hσ D.hirr
  let iso := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso (pvSite p) D.U ℓ
    ((pvSite p).inclusion.map D.jU ≫ tStructure p) ((tComp p).restrictOpen ((pvSite p).inclusion.map D.jU))
    (AlgebraicClosure (ZMod p)) φ ψ N h₁ h₂ 2
  exact @Equiv.subsingleton _ _ (iso.toLinearEquiv (R := ℚ_[ℓ])).toEquiv h

theorem _root_.PrimeSpectrum.finite_closedPoints_of_isClosed_not_generic {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] (C : Set (PrimeSpectrum A)) (hC : IsClosed C)
    (h0 : (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∉ C) :
    C.Finite ∧ ∀ x ∈ C, IsClosed ({x} : Set (PrimeSpectrum A)) := by
  obtain ⟨J, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).1 hC
  have hJ : ¬ J ≤ ⊥ := fun h => h0 (by
    rw [PrimeSpectrum.mem_zeroLocus]; exact fun x hx => h hx)
  obtain ⟨a, haJ, ha⟩ : ∃ a ∈ J, a ≠ 0 := by
    by_contra hcon
    refine hJ fun x hx => ?_
    by_contra hx0
    exact hcon ⟨x, hx, fun h => hx0 (by simp [h])⟩
  have hmax : ∀ x : PrimeSpectrum A, x ∈ PrimeSpectrum.zeroLocus (J : Set A) → x.asIdeal.IsMaximal := by
    intro x hx
    have hax : a ∈ x.asIdeal := hx haJ
    have : x.asIdeal ≠ ⊥ := fun h => ha (by simpa [h] using hax)
    exact Ideal.isMaximal_of_isPrime_of_ne_bot x.asIdeal this
  refine ⟨?_, fun x hx => (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2 (hmax x hx)⟩
  have hfin : (Ideal.span {a}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing A _ |>.subset le_rfl
  refine (hfin.preimage (f := fun x : PrimeSpectrum A => x.asIdeal)
    (fun x _ y _ h => PrimeSpectrum.ext h)).subset ?_
  intro x hx
  have hax : a ∈ x.asIdeal := hx haJ
  refine ⟨⟨x.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hax⟩, ?_⟩
  rintro q ⟨hq, hqa⟩ hqx
  have hqm : q.IsMaximal := by
    haveI := hq
    refine Ideal.isMaximal_of_isPrime_of_ne_bot q ?_
    intro h
    have := (Ideal.span_singleton_le_iff_mem _).1 hqa
    simp [h] at this
    exact ha this
  exact (hqm.eq_of_le x.isPrime.ne_top hqx).ge

instance : IsDomain (tRing p) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers
    ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero Polynomial.X_ne_zero
      (by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p))))
instance : IsNoetherianRing (tRing p) := inferInstance

instance : Ring.KrullDimLE 1 (tRing p) := by
  rw [Ring.krullDimLE_iff]
  have h := topologicalKrullDim_tScheme p
  change topologicalKrullDim (PrimeSpectrum (tRing p)) = 1 at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  exact h.le

/-- A scheme admitting an open immersion into a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isOpenImmersion' {Y Z : Scheme} (hZ : IsNoetherian Z) (r : Y ⟶ Z)
    [IsOpenImmersion r] : IsNoetherian Y where
  toIsLocallyNoetherian :=
    haveI := hZ.toIsLocallyNoetherian
    isLocallyNoetherian_of_isOpenImmersion r
  toCompactSpace :=
    have : TopologicalSpace.NoetherianSpace Y :=
      haveI := hZ
      (Scheme.Hom.isOpenEmbedding r).isInducing.noetherianSpace
    inferInstance

set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- `F = R¹π_! 𝓛` is isogenous to a lisse sheaf on a nonempty open `V` of `T'`
(`higherDirectImageLisseLocusInput_higherDirectImageShriek` for the base change `g'` of `π` to `V`, plus the
base-change isogeny `F|_V ≃ R¹g'_!(𝓛|_U')`).  Only an isogeny is available: "lisse" is not invariant under
isogeny of `ℓ`-adic sheaves in general (w5: `i_*(ℤ/ℓ)` is isogenous to `0`). -/
theorem pv_exists_lisse_open :
    ∃ (V : (pvSite p).Scheme) (jV : V ⟶ pvT p) (_ : IsNoetherian V.1),
      IsOpenImmersion ((pvSite p).inclusion.map jV) ∧ Nonempty V.1 ∧
      ∃ (G : LAdicSheaf (pvSite p) V ℓ) (_ : G.IsLisse)
        (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶ G)
        (ψ : G ⟶ LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ),
        φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _ := by
  have : IsReduced (pvT p).1 := inferInstanceAs (IsReduced (Spec (.of (tRing p))))
  have : Nonempty (pvT p).1 := inferInstanceAs (Nonempty (PrimeSpectrum (tRing p)))
  have hL : (pvL p ℓ ρ hρ).IsLisse :=
    LAdicSheaf.representationSheaf_isLisse (pvSite p) (pvX p) (xBase p) ρ hρ
  have key := @LAdicSheaf.higherDirectImageLisseLocusInput_higherDirectImageShriek (pvSite p) ℓ
    (by infer_instance) (by infer_instance) (by infer_instance) _ (lowerShriekConstructibilityInput _)
  obtain ⟨V, jV, hop, hV, h⟩ := key (pvX p) (pvT p) (pvPi p) (pvL p ℓ ρ hρ) hL inferInstance
  have hVN : IsNoetherian V.1 := isNoetherian_of_isOpenImmersion' (inferInstanceAs (IsNoetherian (tScheme p)))
    ((pvSite p).inclusion.map jV)
  refine ⟨V, jV, hVN, hop, hV, ?_⟩
  let P : Scheme := Limits.pullback (piMap p) ((pvSite p).inclusion.map jV)
  have hP : (pvSite p).Contains P :=
    Scheme.size_lt_of_isOpenImmersion (Limits.pullback.fst (piMap p) ((pvSite p).inclusion.map jV))
      (pvX p).2
  let U' : (pvSite p).Scheme := ⟨P, hP⟩
  let jU : U' ⟶ pvX p := ⟨Limits.pullback.fst (piMap p) ((pvSite p).inclusion.map jV)⟩
  let g' : U' ⟶ V := ⟨Limits.pullback.snd (piMap p) ((pvSite p).inclusion.map jV)⟩
  have hpb : IsPullback ((pvSite p).inclusion.map jU) ((pvSite p).inclusion.map g')
      ((pvSite p).inclusion.map (pvPi p)) ((pvSite p).inclusion.map jV) :=
    IsPullback.of_hasPullback _ _
  have : IsOpenImmersion ((pvSite p).inclusion.map jU) :=
    inferInstanceAs (IsOpenImmersion (Limits.pullback.fst _ _))
  have hU'N : IsNoetherian U'.1 :=
    isNoetherian_of_isOpenImmersion' (inferInstanceAs (IsNoetherian (arrangementScheme (ZMod p))))
      ((pvSite p).inclusion.map jU)
  have : LocallyOfFiniteType ((pvSite p).inclusion.map g') :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : QuasiCompact ((pvSite p).inclusion.map g') :=
    inferInstanceAs (QuasiCompact (Limits.pullback.snd _ _))
  have : IsSeparated ((pvSite p).inclusion.map g') :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd _ _))
  have : CompactSpace ((pvSite p).inclusion.obj V) := (inferInstance : CompactSpace V.1)
  have : QuasiSeparatedSpace ((pvSite p).inclusion.obj V) :=
    @IsLocallyNoetherian.quasiSeparatedSpace V.1 IsNoetherian.toIsLocallyNoetherian
  obtain ⟨jg', -⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    ((pvSite p).inclusion.map g')
  have hlisse := h V U' (𝟙 V) jU g' jg' (by rw [CategoryTheory.Functor.map_id]; infer_instance)
    (by rw [Category.id_comp]; exact hpb) 1
  have hc := @LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput
    (pvSite p) ℓ _ (by infer_instance) (by infer_instance) (by infer_instance) (pvX p) (pvT p) _ _
    (pvPi p) (pvComp p) _ _ _ (lowerShriekConstructibilityInput _) (pvL p ℓ ρ hρ) 1
  have hc' := @LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput
    (pvSite p) ℓ _ (by infer_instance) (by infer_instance) (by infer_instance) U' V _ _
    g' jg' _ _ _ (lowerShriekConstructibilityInput _)
    (LAdicSheaf.inverseImage jU (pvL p ℓ ρ hρ)) 1
  exact ⟨_, hlisse, _, _, _,
    (@LAdicSheaf.higherDirectImageShriekBaseChangeHom_comp_inv (pvSite p) ℓ _ (by infer_instance) (by infer_instance) (by infer_instance)
      (pvX p) (pvT p) U' V _ _ _ _ (pvPi p) (pvComp p) g' _ _ _ jg' jU jV hpb (pvL p ℓ ρ hρ) 1 hc hc'),
    (@LAdicSheaf.higherDirectImageShriekBaseChangeInv_comp (pvSite p) ℓ _ (by infer_instance) (by infer_instance) (by infer_instance)
      (pvX p) (pvT p) U' V _ _ _ _ (pvPi p) (pvComp p) g' _ _ _ jg' jU jV hpb (pvL p ℓ ρ hρ) 1 hc hc')⟩

/-- `T' = Spec 𝔽_p[r][1/(r(r-1))]` is the basic open `D(r(r-1))` of `𝔸¹`. -/
lemma tStructure_eq_comp : tStructure p =
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (tRing p))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p)))) := by
  rw [tStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- A nonempty open `V` of `T' = 𝔸¹ ∖ {0,1}` is connected, smooth of relative dimension one over
`𝔽_p` and geometrically connected (`T'` is an irreducible smooth curve with geometrically
irreducible fibre; `V ⊆ T'` is dense open). -/
theorem pv_open_geometry (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV)) (hne : Nonempty V.1) :
    ConnectedSpace V.1 ∧ SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jV ≫ tStructure p) ∧
    ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV ≫ tStructure p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) := by
  set j : V.1 ⟶ tScheme p := (pvSite p).inclusion.map jV with hj
  set e := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (tRing p)))
  set h := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))
  have hg : ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p))
  have hdom : IsDomain (tRing p) := inferInstance
  have he : IsOpenImmersion e :=
    inferInstanceAs (IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (Localization.Away
        ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)))))))
  have hirr : IrreducibleSpace ↥(Spec (.of (Polynomial (ZMod p)))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
  have hjc : j ≫ tStructure p = (j ≫ e) ≫ h := by rw [tStructure_eq_comp, Category.assoc]
  refine ⟨?_, ?_, ?_⟩
  · have : IrreducibleSpace V.1 := (j ≫ e).isOpenEmbedding.irreducibleSpace
    infer_instance
  · have h1 : SmoothOfRelativeDimension 1 (tStructure p) := by
      have := Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away (ZMod p)
        ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1))
      exact this
    have := smoothOfRelativeDimension_comp (n := 0) (m := 1) j (tStructure p)
    simpa using this
  · rw [hjc]
    set kb := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
    have := Stacks.GenericFiniteEtale.isDomain_polynomial_tensorProduct (ZMod p)
      (AlgebraicClosure (ZMod p))
    have : IrreducibleSpace ↥(Spec (.of (TensorProduct (ZMod p) (Polynomial (ZMod p))
        (AlgebraicClosure (ZMod p))))) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
    have : IrreducibleSpace ↥(Limits.pullback h kb) := by
      have := (pullbackSpecIso (ZMod p) (Polynomial (ZMod p)) (AlgebraicClosure (ZMod p))).hom
      haveI : Nonempty ↥(Limits.pullback h kb) :=
        ⟨(pullbackSpecIso (ZMod p) (Polynomial (ZMod p)) (AlgebraicClosure (ZMod p))).inv.base
          (Nonempty.some inferInstance)⟩
      exact (pullbackSpecIso (ZMod p) (Polynomial (ZMod p)) (AlgebraicClosure (ZMod p))).hom.isOpenEmbedding.irreducibleSpace
    have : Surjective kb := ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    have : Nonempty ↥(Limits.pullback ((j ≫ e) ≫ h) kb) := by
      obtain ⟨z, -⟩ := (Limits.pullback.fst ((j ≫ e) ≫ h) kb).surjective
        hne.some
      exact ⟨z⟩
    have : Nonempty ↥(Limits.pullback (j ≫ e) (Limits.pullback.fst h kb)) :=
      ⟨(Limits.pullbackRightPullbackFstIso h kb (j ≫ e)).inv.base (Nonempty.some inferInstance)⟩
    have : IrreducibleSpace ↥(Limits.pullback (j ≫ e) (Limits.pullback.fst h kb)) :=
      (Limits.pullback.snd (j ≫ e) (Limits.pullback.fst h kb)).isOpenEmbedding.irreducibleSpace
    have : IrreducibleSpace ↥(Limits.pullback ((j ≫ e) ≫ h) kb) := by
      haveI : IsIso (Limits.pullbackRightPullbackFstIso h kb (j ≫ e)).inv := inferInstance
      exact (Limits.pullbackRightPullbackFstIso h kb (j ≫ e)).inv.isOpenEmbedding.irreducibleSpace
    infer_instance

/-- The structure morphism `V ⟶ Spec 𝔽_p` of an object over `T'`. -/
abbrev pvFmap {V : (pvSite p).Scheme} (jV : V ⟶ pvT p) : V.1 ⟶ Spec (.of (ZMod p)) :=
  (pvSite p).inclusion.map jV ≫ tStructure p

set_option synthInstance.maxHeartbeats 400000 in
/-- `T'_k̄` is irreducible. -/
theorem irreducibleSpace_tBaseChange [Nonempty ↥(Limits.pullback (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p))))] :
    IrreducibleSpace ↥(Limits.pullback (tStructure p)
      (Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := by
  set e := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (tRing p)))
  set h := Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))
  have he : IsOpenImmersion e :=
    inferInstanceAs (IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (Localization.Away
        ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)))))))
  set kb := Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have := Stacks.GenericFiniteEtale.isDomain_polynomial_tensorProduct (ZMod p)
    (AlgebraicClosure (ZMod p))
  have : IrreducibleSpace ↥(Spec (.of (TensorProduct (ZMod p) (Polynomial (ZMod p))
      (AlgebraicClosure (ZMod p))))) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
  have hirr : IrreducibleSpace ↥(Limits.pullback h kb) := by
    haveI : Nonempty ↥(Limits.pullback h kb) :=
      ⟨(pullbackSpecIso (ZMod p) (Polynomial (ZMod p)) (AlgebraicClosure (ZMod p))).inv.base
        (Nonempty.some inferInstance)⟩
    exact (pullbackSpecIso (ZMod p) (Polynomial (ZMod p))
      (AlgebraicClosure (ZMod p))).hom.isOpenEmbedding.irreducibleSpace
  have hts : tStructure p = e ≫ h := tStructure_eq_comp
  let φ : Limits.pullback (tStructure p) kb ⟶ Limits.pullback h kb :=
    (Limits.pullback.congrHom hts rfl).hom ≫ (Limits.pullbackRightPullbackFstIso h kb e).inv ≫
      Limits.pullback.snd e (Limits.pullback.fst h kb)
  have : IsOpenImmersion φ := inferInstance
  exact φ.isOpenEmbedding.irreducibleSpace

/-- Geometry: for `V ⊆ T'` nonempty open, `V ×_{T'} T'_k̄` is connected, and open dense in `T'_k̄`. -/
theorem pv_geometry_baseChange (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV)) (hne : Nonempty V.1) :
    ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV)
      (Limits.pullback.fst (tStructure p)
        (Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) ∧
    Dense (Set.range (Limits.pullback.snd ((pvSite p).inclusion.map jV)
      (Limits.pullback.fst (tStructure p)
        (Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) := by
  obtain ⟨-, -, hgc⟩ := pv_open_geometry (p := p) V jV hop hne
  set kb := Stacks.Frobenius.specAlgebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  set o' := (pvSite p).inclusion.map jV
  let iso := Limits.pullbackRightPullbackFstIso (tStructure p) kb o'
  have hconn : ConnectedSpace ↥(Limits.pullback o' (Limits.pullback.fst (tStructure p) kb)) := by
    haveI := hgc
    exact Function.Surjective.connectedSpace (f := iso.inv.base) (α := ↥(Limits.pullback (o' ≫ tStructure p) kb))
      (Scheme.homeoOfIso iso.symm).surjective iso.inv.base.hom.continuous
  refine ⟨hconn, ?_⟩
  haveI : Nonempty ↥(Limits.pullback (tStructure p) kb) :=
    ⟨(Limits.pullback.snd o' (Limits.pullback.fst (tStructure p) kb)).base (Nonempty.some hconn.toNonempty)⟩
  haveI := irreducibleSpace_tBaseChange (p := p)
  exact (Limits.pullback.snd o' (Limits.pullback.fst (tStructure p) kb)).isOpenEmbedding.isOpen_range.dense
    (@Set.range_nonempty _ _ hconn.toNonempty _)

open CategoryTheory.LAdicTower in
set_option maxHeartbeats 200000 in
set_option synthInstance.maxHeartbeats 200000 in
variable (p ℓ ρ hρ) in
theorem pv_exists_open_towerLC :
    ∃ (V : (pvSite p).Scheme) (jV : V ⟶ pvT p), IsOpenImmersion ((pvSite p).inclusion.map jV) ∧
      Nonempty V.1 ∧
      ∀ (Z : Scheme.{0}) (h : Z ⟶ V.1) (n : ℕ),
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{1} ℤ_[ℓ] Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0, 0} ℤ_[ℓ] (h ≫ (pvSite p).inclusion.map jV)).obj
        (towerObj (LAdicSheaf.lowerShriekTower (pvSite p) ℓ (pvPi p) (pvComp p) (pvL p ℓ ρ hρ) 1) n)) := by
  classical
  have : IsReduced (pvT p).1 := inferInstanceAs (IsReduced (Spec (.of (tRing p))))
  have : Nonempty (pvT p).1 := inferInstanceAs (Nonempty (PrimeSpectrum (tRing p)))
  have hc : CompactSpace ((pvSite p).inclusion.obj (pvT p)) :=
    inferInstanceAs (CompactSpace (Spec (.of (tRing p))))
  let F := LAdicSheaf.flatModel (pvSite p) ℓ (pvL p ℓ ρ hρ)
  let Q := towerObj (LAdicSheaf.padicTower (pvSite p) (pvX p) ℓ F) 0
  have hm : 0 < ℓ ^ (0 + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
  have hQ : ℓ ^ (0 + 1) • 𝟙 Q = 0 := LAdicSheaf.pow_nsmul_id_padicTower_obj (pvSite p) ℓ F 0
  let P : ℤ → EtaleModules.{0, 0} ℤ_[ℓ] (tScheme p) := fun s =>
    (lowerShriekHomology ℤ_[ℓ] ((pvSite p).inclusion.map (pvPi p)) (pvComp p) s).obj Q
  have hQt := isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero Q _ hm hQ
  have hPc : ∀ s, IsBigSiteConstructibleEtaleModule (pvSite p) (pvT p) ℤ_[ℓ] (P s) := fun s =>
    IsBigSiteConstructibleEtaleModule.of_iso (pvSite p) ℤ_[ℓ]
      (lowerShriekHomologyIsoHomologyDerivedLowerShriek ℤ_[ℓ] _ (pvComp p) Q s).symm
      (lowerShriekConstructibilityInput (pvSite p) ((pvSite p).inclusion.map (pvPi p)) (pvComp p) ℤ_[ℓ] Q
        (LAdicSheaf.isConstructibleEtaleModule_padicTower F 0) hQt s)
  obtain ⟨N, hZ⟩ := exists_isZero_lowerShriekHomology_of_nsmul_id_eq_zero ℤ_[ℓ] ((pvSite p).inclusion.map (pvPi p)) (pvComp p)
  obtain ⟨V, o, ho, hV, hlc⟩ := exists_isOpenImmersion_forall_isFiniteTypeLocallyConstant (pvSite p)
    ℤ_[ℓ] (Finset.range (N + 1)) (pvT p)
    (fun n : ℕ => (etaleModulesToSmallEtale (pvSite p) (pvT p) ℤ_[ℓ]).obj (P n))
    (fun n _ => hPc n)
  refine ⟨V, o, ho, hV, fun Z h n => ?_⟩
  have h0 : ∀ s : ℤ, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{1} ℤ_[ℓ]
      Z.smallEtaleTopology ((etaleModuleInverseImage.{0, 0} ℤ_[ℓ]
        (h ≫ (pvSite p).inclusion.map o)).obj (P s)) := by
    intro s
    by_cases hs : s < 0 ∨ (N : ℤ) < s
    · have := (etaleModuleInverseImageAdj.{0, 0} ℤ_[ℓ] (h ≫ (pvSite p).inclusion.map o)).isLeftAdjoint
      have : (etaleModuleInverseImage.{0, 0} ℤ_[ℓ]
          (h ≫ (pvSite p).inclusion.map o)).PreservesZeroMorphisms :=
        Functor.preservesZeroMorphisms_of_isLeftAdjoint _
      exact ObjectProperty.prop_of_isZero
        (Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0, 1, 0}
          Z.smallEtaleTopology ℤ_[ℓ]) (Functor.map_isZero _ (hZ Q _ hm hQ s hs))
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m := ⟨s.toNat, by omega⟩
      have h1 := isFiniteTypeLocallyConstant_etaleModuleInverseImage_comp (𝟙 V) o (P m)
        (hlc m (Finset.mem_range.2 (by omega)))
      rw [Category.id_comp] at h1
      have h2 := isFiniteTypeLocallyConstant_etaleModuleInverseImage h ℤ_[ℓ] _ h1
      exact ObjectProperty.prop_of_iso
        (Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0, 1, 0}
          Z.smallEtaleTopology ℤ_[ℓ])
        ((etaleModuleInverseImageCompIso.{0, 0} ℤ_[ℓ] h ((pvSite p).inclusion.map o)).app (P m)).symm h2
  exact @DirichletWeylBound.CharSum.PV.isFiniteTypeLocallyConstant_inverseImage_lowerShriekTower
    (pvSite p) ℓ _ (by infer_instance) (by infer_instance) (by infer_instance) (pvX p) (pvT p)
    (by infer_instance) (pvPi p) (by infer_instance) (by infer_instance) (by infer_instance)
    (pvComp p) (pvL p ℓ ρ hρ) Z (h ≫ (pvSite p).inclusion.map o) h0 1 n

/-- `H¹_c(X'_k̄, 𝓛) = 0` rationally: Poincaré duality + Artin vanishing on the smooth affine
irreducible surface `X'` (`subsingleton_rationalGeometricCompactlySupportedCohomology_of_lt_dim_affine`
with `d = 2`, `i = 1`). -/
theorem pvA_one_subsingleton (hℓ : ℓ ≠ p) : Subsingleton (pvA p ℓ ρ hρ 1) :=
  DirichletWeylBound.CharSum.PV.subsingleton_rationalGeometricCompactlySupportedCohomology_of_lt_dim_affine
    (pvSite p) ℓ (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ (pvX p)
    (arrangementStructure (ZMod p)) (xComp p) 2 (xBase p) ρ hρ 1 (by norm_num)

/--  `H⁰_c(T', R¹π_! 𝓛) = 0`: by Leray `B 0 ≃ A 1`, and `A 1 = H¹_c(X'_k̄, 𝓛) = 0`
(`pvA_one_subsingleton`, Poincaré duality + Artin vanishing). -/
theorem pvB_zero (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) :
    Subsingleton (pvB p ℓ ρ hρ 0) := by
  obtain ⟨e⟩ := pv_leray (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ 1
  haveI := pvA_one_subsingleton (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ
  have h : (1 : ℤ) - 1 = 0 := by norm_num
  exact (h ▸ e.symm.toEquiv).subsingleton

/-- The compactly supported `H¹_c` of the fibre of `π : X' → T'` over a point `w` of `T'`, with
coefficients in the Kummer sheaf `𝓛`. -/
abbrev pvFibreH1c (w : (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w)]
    [Fintype ((pvT p).1.residueField w)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w) kbar]
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w)))
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w)] : ModuleCat ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology
    (k := (pvT p).1.residueField w) (pvSite p)
    ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w) hB) ℓ
    (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w) jw kbar
    (LAdicSheaf.inverseImage
      (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w) :
        (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1

/-- (sorried leaf, own task) **Finite-dimensionality of the fibre `H¹_c`** for the fibre of `π` over a
closed point `w` of `T'` (any compactification): the fibre is a curve over the finite field `κ(w)`
(finite type; Rapport 2.10 / the fibre-family version `fibre_finiteDimensional`). -/
theorem pvFibre_finiteDimensional (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1))) :
    FiniteDimensional ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw) := by
  haveI : CharP ((pvT p).1.residueField w.1) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w.1).hom.injective p
  obtain ⟨n, -, hcard⟩ := FiniteField.card ((pvT p).1.residueField w.1) p
  have h := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    (pvSite p) ℓ kbar p _ hcard hℓ
    ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB)
    (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw
  exact h _ 1

/-- Closed points of the fibre `π⁻¹(w)` map to closed points of `X'`. -/
theorem pvFibre_closedPoint_map (w : closedPoints (tScheme p))
    (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1)) :
    (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1 ∈
      closedPoints (arrangementScheme (ZMod p)) := by
  haveI : JacobsonSpace (tScheme p) :=
    LocallyOfFiniteType.jacobsonSpace (tStructure p)
  haveI : JacobsonSpace (arrangementScheme (ZMod p)) :=
    LocallyOfFiniteType.jacobsonSpace (arrangementStructure (ZMod p))
  haveI : JacobsonSpace ((pvSite p).inclusion.obj (pvX p)) :=
    inferInstanceAs (JacobsonSpace (arrangementScheme (ZMod p)))
  haveI : JacobsonSpace ((pvSite p).inclusion.obj (pvT p)) :=
    inferInstanceAs (JacobsonSpace (tScheme p))
  haveI : LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :=
    locallyOfFiniteType_fiberι (piMap p) w.1 (mem_closedPoints_iff.1 w.2)
  exact (((pvSite p).inclusion.map (pvPi p)).fiberι w.1).closePoints_subset_preimage_closedPoints z.2

open Assembly Classical in
theorem sum_algHom_filter_eq_tFibre (cs : Fin 5 → MulChar (ZMod p) ℂ) {N : ℕ} [NeZero N]
    (w : closedPoints (tScheme p))
    [Fintype (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N)] :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N =>
        (piMap p).base (kerPt ψ).1 = w.1),
      ∏ i, Assembly.liftChar (cs i) N (ψ (unitElt p i)) =
    ∑ r' ∈ tFibre (n := N) w, ∑ t : GaloisField p N,
      ∏ i, Assembly.liftChar (cs i) N (unitFactor (r', t) i) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp (algHomEquiv (ZMod p) (GaloisField p N)).symm]
  have key : ∀ x : {x : GaloisField p N × GaloisField p N //
      x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0},
      (if (piMap p).base (kerPt ((algHomEquiv (ZMod p) (GaloisField p N)).symm x)).1 = w.1 then
        ∏ i, Assembly.liftChar (cs i) N (((algHomEquiv (ZMod p) (GaloisField p N)).symm x)
          (unitElt p i)) else 0) =
      if x.1.1 ∈ tFibre (n := N) w then ∏ i, Assembly.liftChar (cs i) N (unitFactor x.1 i) else 0 := by
    rintro ⟨⟨r, t⟩, h⟩
    have hr : r * (r - 1) ≠ 0 := by
      intro h0; apply h; simp [h0]
    have e1 : (piMap p).base (kerPt ((algHomEquiv (ZMod p) (GaloisField p N)).symm ⟨(r, t), h⟩)).1 =
        (tPt r hr).1 := ptAlg_comp_piAlg_eq r t h hr
    have e2 := algHomEquiv_apply_unitElt (p := p)
      ((algHomEquiv (ZMod p) (GaloisField p N)).symm ⟨(r, t), h⟩)
    rw [Equiv.apply_symm_apply] at e2
    have e3 : (r ∈ tFibre (n := N) w) ↔ (tPt r hr).1 = w.1 := by
      simp only [tFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hr', h'⟩
        exact congrArg Subtype.val h'
      · intro h'
        exact ⟨hr, Subtype.ext h'⟩
    simp only [e1]
    have e4 : ∀ i, ((algHomEquiv (ZMod p) (GaloisField p N)).symm ⟨(r, t), h⟩) (unitElt p i) =
        unitFactor (r, t) i := fun i => (congrFun e2 i).symm
    simp only [e4]
    exact if_congr e3.symm rfl rfl
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  set G : GaloisField p N × GaloisField p N → ℂ := fun x =>
    if x.1 ∈ tFibre (n := N) w then ∏ i, Assembly.liftChar (cs i) N (unitFactor x i) else 0 with hG
  have h1 : ∑ x : {x : GaloisField p N × GaloisField p N //
      x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0}, G x.1 =
      ∑ x : GaloisField p N × GaloisField p N, G x := by
    rw [← Finset.sum_filter_of_ne (p := fun x : GaloisField p N × GaloisField p N =>
      x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0) (f := G)
      (fun x _ hx => by
        by_contra h
        apply hx
        simp only [hG]
        split_ifs
        · exact prod_liftChar_unitFactor_eq_zero cs x (by simpa using h)
        · rfl),
      Finset.sum_subtype _ (p := fun x : GaloisField p N × GaloisField p N =>
        x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0) (fun x => by simp) G]
  refine h1.trans ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : GaloisField p N, ∑ y, G (x, y) = if x ∈ tFibre (n := N) w then
      ∑ t, ∏ i, Assembly.liftChar (cs i) N (unitFactor (x, t) i) else 0 := by
    intro x
    simp only [hG]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Point count on the fibre**.  For a closed point `w` of `T'` of degree `n`
and `r ∈ 𝔽_{p^N}` over `w` (`n ∣ N`), the sum over the closed points `z` of the fibre `π⁻¹(w)` of
degree `d ∣ N/n` over `κ(w)` of `d · (Kummer Frobenius value of the image y of z)^{(N/n)/d}`
is `ψ_N(r) χ_N(1-r) · I_{χ_N}(r)`: such points correspond to `κ(w)`-points `t` of `𝔸¹ ∖ {0,1,1/r}` over
`𝔽_{p^N}`, and `frobValue (pyTuple χ ψ) y = ψ(N r) χ(N(1-r)) χ(N t) χ̄(N(t-1)) χ̄(N(rt-1))`
(units `r, 1-r, w, w-1, rw-1`).  Same as the fibre-family point count `fibre_finsum_eq_fibreSumSeq` with the constant twist `ψ_N(r)χ_N(1-r)`; uses the identification
`X' ≃ T'[w][1/(w(w-1)(rw-1))]` (`exists_ringEquiv_arrangementRing_famRing`, `fibreArrowIso`). -/
theorem pvFibre_pointSum (χ ψ : MulChar (ZMod p) ℂ) (ι : ℚ_[ℓ] →+* ℂ)
    (w : closedPoints (tScheme p))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)]
    (n : ℕ) [CharP ((pvT p).1.residueField w.1) p]
    (hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ n)
    {N : ℕ} (hN : 1 ≤ N) (hdvd : n ∣ N) (r : GaloisField p N) (hr : r * (r - 1) ≠ 0)
    (hw : (tPt r hr).1 = w.1)
    (c : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1) → ℚ_[ℓ])
    (hc : ∀ z, ι (c z) = frobValue (Assembly.pyTuple χ ψ)
      ⟨(((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1, pvFibre_closedPoint_map w z⟩) :
    ι (∑ᶠ (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
      (_ : residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 ∣ N / n),
      (residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 : ℚ_[ℓ]) *
        c z ^ (N / n / residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1)) =
      (Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r)) *
        fibreSum (Assembly.liftChar χ N) r := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  haveI hfin : Finite (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1)) :=
    finite_residueField (tStructure p) w.1 w.2
  haveI hlf : @LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) :=
    ‹LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)›
  -- the degree of `w`
  have hnd : residueDegree (tStructure p) w.1 = n := by
    rw [residueDegree_tStructure_eq_finrank_quotient]
    have hmax : (PrimeSpectrum.asIdeal w.1).IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 w.2
    letI : Field (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := Ideal.Quotient.field _
    let eL := Stacks.Chow.quotientEquivResidueFieldSpec (CommRingCat.of (tRing p)) w.1
    haveI : Finite (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := Finite.of_equiv _ eL.symm.toEquiv
    haveI : Module.Finite (ZMod p) (tRing p ⧸ PrimeSpectrum.asIdeal w.1) := Module.Finite.of_finite
    have hc : Nat.card (tRing p ⧸ PrimeSpectrum.asIdeal w.1) = p ^ n := by
      rw [Nat.card_congr eL.toEquiv, Nat.card_eq_fintype_card, hcard]
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := tRing p ⧸ PrimeSpectrum.asIdeal w.1)
    rw [Nat.card_zmod, hc] at h2
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h2).symm
  let g : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1) → closedPoints (arrangementScheme (ZMod p)) := fun z =>
    ⟨(((pvSite p).inclusion.map (pvPi p)).fiberι w.1).base z.1, pvFibre_closedPoint_map w z⟩
  have ginj : Function.Injective g := fun a b h =>
    Subtype.ext ((((pvSite p).inclusion.map (pvPi p)).fiberι w.1).isEmbedding.injective (congrArg Subtype.val h))
  set dz : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1) → ℕ := fun z =>
    residueDegree (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) z.1 with hdz
  set D : closedPoints (arrangementScheme (ZMod p)) → ℕ := fun Q =>
    residueDegree (arrangementStructure (ZMod p)) Q.1 with hD
  have gdeg : ∀ z, D (g z) = n * dz z := fun z => by
    show residueDegree (arrangementStructure (ZMod p)) (((pvSite p).inclusion.map (pvPi p)).fiberι w.1 z.1) = _
    rw [pv_fibre_residueDegree w z.1 (mem_closedPoints_iff.1 z.2), hnd]
  have gfib : ∀ z, (piMap p).base (g z).1 = w.1 := fun z => by
    have := (Set.ext_iff.1 (((pvSite p).inclusion.map (pvPi p)).range_fiberι w.1) (g z).1).1 ⟨z.1, rfl⟩
    exact this
  have gsurj : ∀ Q : closedPoints (arrangementScheme (ZMod p)), (piMap p).base Q.1 = w.1 →
      ∃ z, g z = Q := fun Q hQ => by
    obtain ⟨z, hz, hzQ⟩ := exists_fibre_closedPoint ((pvSite p).inclusion.map (pvPi p)) Q.1 (mem_closedPoints_iff.1 Q.2) w.1 hQ
    exact ⟨⟨z, mem_closedPoints_iff.2 hz⟩, Subtype.ext hzQ⟩
  have hfinz : {z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1) | dz z ∣ N / n}.Finite := by
    refine (Set.Finite.preimage ginj.injOn
      (finite_setOf_closedPoints_residueDegree_le (arrangementStructure (ZMod p)) N)).subset ?_
    intro z hz
    have h1 : n * dz z ∣ N := by
      have := Nat.mul_dvd_mul_left n (show dz z ∣ N / n from hz)
      rwa [Nat.mul_div_cancel' hdvd] at this
    show D (g z) ≤ N
    rw [gdeg]
    exact Nat.le_of_dvd (by omega) h1
  set cs := Assembly.pyTuple χ ψ with hcs
  haveI : Finite (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) :=
    Finite.of_equiv _ (algHomEquiv (ZMod p) (GaloisField p N)).symm
  letI : Fintype (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N) := Fintype.ofFinite _
  set S := hfinz.toFinset with hS
  set Ψw := Finset.univ.filter (fun ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N =>
        (piMap p).base (kerPt ψ).1 = w.1) with hΨ
  have hSum : (∑ᶠ (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1)) (_ : dz z ∣ N / n),
      (dz z : ℚ_[ℓ]) * c z ^ (N / n / dz z)) = ∑ z ∈ S, (dz z : ℚ_[ℓ]) * c z ^ (N / n / dz z) :=
    finsum_mem_eq_finite_toFinset_sum (fun z => (dz z : ℚ_[ℓ]) * c z ^ (N / n / dz z)) hfinz
  have hL : ι (∑ᶠ (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1)) (_ : dz z ∣ N / n),
      (dz z : ℚ_[ℓ]) * c z ^ (N / n / dz z)) =
      ∑ z ∈ S, (dz z : ℂ) * frobValue cs (g z) ^ (N / n / dz z) := by
    rw [hSum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_natCast, map_pow, hc z]
  have h1 : (n : ℂ) * ∑ z ∈ S, (dz z : ℂ) * frobValue cs (g z) ^ (N / n / dz z) =
      ∑ z ∈ S, (D (g z) : ℂ) * frobValue cs (g z) ^ (N / D (g z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gdeg z, Nat.div_div_eq_div_mul]
    push_cast; ring
  have hDN : ∀ φ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N, D (kerPt φ) ∣ N := by
    intro φ
    have h := natCard_kerPt_fibre hN (kerPt φ)
    by_contra h'
    rw [if_neg h'] at h
    have h2 : Nonempty {ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N //
        kerPt ψ = kerPt φ} := ⟨⟨φ, rfl⟩⟩
    have := Nat.card_pos (α := {ψ : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p N //
        kerPt ψ = kerPt φ})
    omega
  set T := S.image g with hT
  have hmaps : ∀ φ ∈ Ψw, kerPt φ ∈ T := by
    intro φ hφ
    have hφ' : (piMap p).base (kerPt φ).1 = w.1 := (Finset.mem_filter.1 hφ).2
    obtain ⟨z, hz⟩ := gsurj (kerPt φ) hφ'
    refine Finset.mem_image.2 ⟨z, ?_, hz⟩
    rw [hS, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have := hDN φ
    rw [← hz, gdeg] at this
    exact Nat.dvd_div_of_mul_dvd this
  have hcardψ : ∀ Q ∈ T, (Ψw.filter (fun φ => kerPt φ = Q)).card = D Q := by
    intro Q hQ
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.1 hQ
    have hz : D (g z) ∣ N := by
      rw [hS, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hzS
      rw [gdeg]
      have := Nat.mul_dvd_mul_left n hzS
      rwa [Nat.mul_div_cancel' hdvd] at this
    have : Ψw.filter (fun φ => kerPt φ = g z) = Finset.univ.filter (fun φ => kerPt φ = g z) := by
      ext φ
      simp only [hΨ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h]; exact gfib z, h⟩
    rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_kerPt_fibre hN, if_pos hz]
  have hgroup : ∑ φ ∈ Ψw, ∏ i, Assembly.liftChar (cs i) N (φ (unitElt p i)) =
      ∑ Q ∈ T, (D Q : ℂ) * (frobValue cs Q ^ (N / D Q)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => frobValue cs Q ^ (N / D Q)) (fun φ hφ => by
        rw [prod_liftChar_eq_frobValue_pow cs hN φ, (Finset.mem_filter.1 hφ).2])]
    rw [Finset.sum_const, hcardψ Q hQ, nsmul_eq_mul]
  have hP3 : ∑ φ ∈ Ψw, ∏ i, Assembly.liftChar (cs i) N (φ (unitElt p i)) =
      (n : ℂ) * (Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r) *
        fibreSum (Assembly.liftChar χ N) r) := by
    rw [hΨ, sum_algHom_filter_eq_tFibre cs w]
    simp_rw [hcs, sum_prod_liftChar_pyTuple]
    rw [sum_tFibre_of_invariant w r hr hw
      (fun x => Assembly.liftChar ψ N x * Assembly.liftChar χ N (1 - x) *
        fibreSum (Assembly.liftChar χ N) x)
      (fun σ x => twistedFibreSum_algEquiv χ ψ hN σ x)]
    rw [card_tFibre w, hnd, if_pos hdvd]
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact_mod_cast this.ne'
  have hfinal : (n : ℂ) * ι (∑ᶠ (z : closedPoints (((pvSite p).inclusion.map (pvPi p)).fiber w.1)) (_ : dz z ∣ N / n),
      (dz z : ℚ_[ℓ]) * c z ^ (N / n / dz z)) =
      (n : ℂ) * (Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r) *
        fibreSum (Assembly.liftChar χ N) r) := by
    rw [hL, h1, ← Finset.sum_image (f := fun Q => (D Q : ℂ) * frobValue cs Q ^ (N / D Q))
      (fun a _ b _ h => ginj h), ← hgroup, hP3]
  exact mul_left_cancel₀ hn0 hfinal

set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 400000 in
/-- **Trace of Frobenius on the fibre `H¹_c`**: for a closed point `w` of `T'` of
degree `n ∣ N` and `r ∈ 𝔽_{p^N}` lying over `w`,
`ι Tr(Frob_w^{N/n} | H¹_c(π⁻¹ w, 𝓛)) = -κ_N(r) I_{χ_N}(r)` with the constant twist
`κ_N(r) = ψ_N(r) χ_N(1 - r)` (`|κ_N(r)| = 1`): the restriction of `𝓛` to the `π`-fibre over `r` is the
Kummer sheaf twisted by the constant rank-one character `ψχ(1-r)` of `π₁(κ(w))`.
Proof (direct, no bridge to the fibre family): `H⁰_c = H²_c = 0` (`pv_exists_geometric_ne_one`), the trace formula
`finsum_trace_representationSheaf_eq` for `pvFibreRep` (isogenous to `𝓛|fibre`), and the point count
`pvFibre_pointSum` (sorried, own task).  (Old plan: `FibreSheaf/FibreH1c.lean` `fibre_finrank_trace_of_eq`, after the bridge between the fibre of `pvPi` over
`w` in `pvSite` and the fibre family, carrying the constant twist (same bridge as `pvFibre_finrank_two`). -/
theorem pvFibre_trace_eq (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (n : ℕ) [CharP ((pvT p).1.residueField w.1) p]
    (hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ n)
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)))
    [FiniteDimensional ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw)]
    {N : ℕ} (hN : 1 ≤ N) (hdvd : n ∣ N) (r : GaloisField p N) (hr : r * (r - 1) ≠ 0)
    (hw : (tPt r hr).1 = w.1) :
    ι (LinearMap.trace ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw)
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom ^ (N / n))) =
      - (Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r)) *
        fibreSum (Assembly.liftChar χ N) r := by
  classical
  obtain ⟨hconn, haff, hsm, hgc⟩ := pv_fibre_geometry (p := p) w
  haveI := hconn
  haveI := haff
  haveI := hsm
  haveI hfin : Finite (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1)) :=
    finite_residueField (tStructure p) w.1 w.2
  haveI hlf : @LocallyOfFiniteType _ (Spec (.of (IsLocalRing.ResidueField
      (((pvSite p).inclusion.obj (pvT p)).presheaf.stalk w.1))))
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((tScheme p).fromSpecResidueField w.1)))
  set Y := ((pvSite p).inclusion.map (pvPi p)).fiber w.1 with hY
  haveI : Nonempty Y := hconn.toNonempty
  let x : GeometricPoint Y := Y.algClosedPoint (Classical.arbitrary _)
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace
    (arrangementScheme (ZMod p)) (xBase p)
    (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1))
  let τ := pvFibreRep (ρ := ρ) w x t
  have hτ : Continuous τ :=
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous).comp
      (etaleFundamentalGroupMap (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) x).continuous
  let f : (pvSite p).obj Y hB ⟶ pvX p :=
    ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1)
  have s0 : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (pvL p ℓ ρ hρ)
      (LAdicSheaf.representationSheaf (pvSite p) (pvX p) (x.map f.hom)
        (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
        (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)) :=
    exists_basePoint_representationSheaf_isogeny (pvSite p) (pvX p) t ρ hρ
  have s1 := exists_inverseImage_representationSheaf_isogeny (ℓ := ℓ) (pvSite p) f x
    (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)
  have hG : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ))
      (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) :=
    (s0.inverseImage f).trans s1
  haveI : ConnectedSpace ↥(Limits.pullback
      (show Y ⟶ Spec (.of ((pvT p).1.residueField w.1)) from
        ((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)
      (Spec.map (CommRingCat.ofHom (algebraMap ((pvT p).1.residueField w.1) kbar)))) := hgc kbar
  -- vanishing of `H⁰_c`, `H²_c`
  have hH0 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar
      (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ)) 0) := by
    haveI := subsingleton_H0_of_isAffine (B := pvSite p)
      (k := (pvT p).1.residueField w.1) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar x τ hτ
    exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
      (k := (pvT p).1.residueField w.1) (X := (pvSite p).obj Y hB)
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar hG 0
  have hH2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar
      (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ)) 2) := by
    obtain ⟨γ, hγ, hne⟩ := pv_exists_geometric_ne_one hp χ ψ hχ hψ ι hdiv hpow hFrob w x t
    haveI := subsingleton_H2_of_geometric_nontrivial (B := pvSite p)
      (k := (pvT p).1.residueField w.1) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard hℓ x
      τ hτ γ hγ hne
    exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
      (k := (pvT p).1.residueField w.1) (X := (pvSite p).obj Y hB)
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar hG 2
  -- trace formula
  have hn1 : 1 ≤ N / n := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
    (Nat.pos_of_dvd_of_pos hdvd hN)
  have key := LAdicSheaf.finsum_trace_representationSheaf_eq
    (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
    (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard hℓ x τ hτ
    (N / n) hn1
  have hR : ∀ i : ℤ, LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
          (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ)) i).hom ^ (N / n)) =
      LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
          (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) i).hom ^ (N / n)) :=
    fun i => LAdicSheaf.trace_frobenius_pow_eq_of_isogenous
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard hG i (N / n)
  set T : ℤ → ℚ_[ℓ] := fun i => LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
          (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ)) i).hom ^ (N / n)) with hT
  have z0 : ∀ (V : ModuleCat ℚ_[ℓ]) [Subsingleton V] (g : V ⟶ V) (m : ℕ),
      LinearMap.trace ℚ_[ℓ] V (g.hom ^ m) = 0 := fun V _ g m => by
    have : g.hom ^ m = 0 := Subsingleton.elim _ _
    simp [this]
  have hT0 : T 0 = 0 := z0 _ _ _
  have hT2 : T 2 = 0 := z0 _ _ _
  have e2 : ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
      LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
          (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) (i : ℤ)).hom ^
            (N / n)) = - T 1 := by
    have e3 : ∀ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
          (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) (i : ℤ)).hom ^
            (N / n)) = (-1 : ℚ_[ℓ]) ^ i * T (i : ℤ) := fun i _ => by
      rw [← hR (i : ℤ)]
    rw [Finset.sum_congr rfl e3]
    simp [Finset.sum_range_succ, hT0, hT2]
  have hpt := pvFibre_pointSum (ℓ := ℓ) χ ψ ι w n hcard hN hdvd r hr hw
    (fun z => ((τ (geometricFrobeniusFamily
            (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) x z) :
            GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0)
    (fun z => pv_fibreRep_frobenius_value χ ψ ι hFrob w x t z
      ⟨_, pvFibre_closedPoint_map w z⟩ rfl)
  have hmain : ι (- T 1) = (Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r)) *
        fibreSum (Assembly.liftChar χ N) r := by
    rw [← e2, ← key]
    simp only [matrix_trace_pow_fin_one]
    exact hpt
  rw [map_neg] at hmain
  change ι (T 1) = _
  linear_combination -hmain

set_option synthInstance.maxHeartbeats 400000 in
/-- **Fibre rank two**: for a closed point `w` of `T'`, the compactly supported `H¹_c` of the fibre of
`π` over `w` with Kummer coefficients has dimension two.  Proof (no bridge to the fibre family needed):
the trace identity `pvFibre_trace_eq` (`ι Tr(F^n) = -S_n`, `S_n` the fibre sums over `𝔽_{p^{deg w · n}}`),
the Frobenius being invertible, and the Euler characteristic statement `fibreEuler_partial`
(`finrank_eq_two_of_trace`). -/
theorem pvFibre_finrank_two (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1))) :
    Module.finrank ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw) = 2 := by
  classical
  haveI : CharP ((pvT p).1.residueField w.1) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w.1).hom.injective p
  haveI := pvFibre_finiteDimensional (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ w hB kbar jw
  set nw := residueDegree (tStructure p) w.1 with hnw
  have hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ nw := by
    letI : Algebra (ZMod p) ((pvT p).1.residueField w.1) :=
      (fieldToResidue (tStructure p) w.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := (pvT p).1.residueField w.1)
    rw [ZMod.card] at this
    convert this using 2
    rfl
  obtain ⟨hn1, x, hx, hxw⟩ := exists_tPt_eq_residueDegree (p := p) w
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hx
  have hx1 : x ≠ 1 := fun h => hx (by simp [h])
  have hex : ∀ n : ℕ, 1 ≤ n → Nonempty (GaloisField p nw →+* GaloisField p (nw * n)) := by
    intro n hn
    have h1 : Module.finrank (ZMod p) (GaloisField p nw) = nw := GaloisField.finrank p (by omega)
    have h2 : Module.finrank (ZMod p) (GaloisField p (nw * n)) = nw * n :=
      GaloisField.finrank p (by positivity)
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_iff_finrank_dvd.2
      (show Module.finrank (ZMod p) (GaloisField p nw) ∣ Module.finrank (ZMod p) (GaloisField p (nw * n)) by
        rw [h1, h2]; exact dvd_mul_right _ _)
    exact ⟨f.toRingHom⟩
  let φ : ∀ n : ℕ, 1 ≤ n → GaloisField p nw →+* GaloisField p (nw * n) := fun n hn => (hex n hn).some
  have hS := @fibreEuler_partial p _ χ nw hn1 x hx0 hx1 φ
  let f : pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw ⟶
      pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p nw hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1)
  have hκ : ‖Assembly.liftChar ψ nw x * Assembly.liftChar χ nw (1 - x)‖ = 1 := by
    rw [norm_mul, norm_apply_eq_one hx0, norm_apply_eq_one (sub_ne_zero.2 hx1.symm), one_mul]
  have hκ0 : Assembly.liftChar ψ nw x * Assembly.liftChar χ nw (1 - x) ≠ 0 := by
    intro h; rw [h] at hκ; simp at hκ
  refine finrank_eq_two_of_trace ι (hS.twist hκ0) (asIso f).toLinearEquiv (fun n hn => ?_)
  have hr : φ n hn x * (φ n hn x - 1) ≠ 0 := by
    have := map_ne_zero (φ n hn) |>.2 hx
    simpa using this
  have hw : (tPt (φ n hn x) hr).1 = w.1 := by
    rw [tPt_map (φ n hn) x hx hr, hxw]
  have h := pvFibre_trace_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar nw hcard jw (N := nw * n) (Nat.mul_pos hn1 hn) (dvd_mul_right _ _) (φ n hn x) hr hw
  rw [Nat.mul_div_cancel_left _ (by omega)] at h
  have hκn : Assembly.liftChar ψ (nw * n) (φ n hn x) * Assembly.liftChar χ (nw * n) (1 - φ n hn x) =
      (Assembly.liftChar ψ nw x * Assembly.liftChar χ nw (1 - x)) ^ n := by
    have e1 : Assembly.liftChar ψ (nw * n) (φ n hn x) = Assembly.liftChar ψ nw x ^ n :=
      liftChar_mul_map ψ hn1 hn (φ n hn) x hx0
    have e2 : Assembly.liftChar χ (nw * n) (φ n hn (1 - x)) = Assembly.liftChar χ nw (1 - x) ^ n :=
      liftChar_mul_map χ hn1 hn (φ n hn) (1 - x) (sub_ne_zero.2 hx1.symm)
    rw [map_sub, map_one] at e2
    rw [e1, e2, mul_pow]
  rw [hκn] at h
  simp only [dif_pos hn]
  convert h using 3
  · rfl
  · rw [neg_mul]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- **Stalk rank two**: for a closed point `y` of `V` (open in `T'`), the geometric
Frobenius of `κ(y)` on the rational stalk of `F|_V = (R¹π_! 𝓛)|_V` at `y` has characteristic polynomial
of degree two, i.e. the stalk `H¹_c(π⁻¹(y), 𝓛)` has dimension two.  Proof: stalk formula
(`higherDirectImageStalkInput_higherDirectImageShriek`) and `FibreSheaf/Assembly.lean` `fibre_finrank_trace`
(`dim H¹_c(fibre, Kummer) = 2`); needs the comparison of the fibre of `pvPi` over `y` with the fibre family
of `FibreSheaf` (same as `pvF_stalk_pure`).  The hypotheses make `ρ` the Kummer representation (without
them the statement is false, e.g. `ρ` trivial gives rank three). -/
theorem pvF_stalk_charpoly_natDegree (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (hlft : LocallyOfFiniteType (pvFmap jV)) (y : closedPoints V.1) :
    (((LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1
      (finite_residueField (pvFmap jV) y.1 y.2)).charpoly)).natDegree = 2 := by
  classical
  haveI := hlft
  have hfin := finite_residueField (pvFmap jV) y.1 y.2
  -- the image point
  set w₀ : (pvT p).1 := ((pvSite p).inclusion.map jV).base y.1 with hw₀
  haveI : IsOpenImmersion ((pvSite p).inclusion.map jV) := hop
  haveI : JacobsonSpace ((pvSite p).inclusion.obj (pvT p)) :=
    inferInstanceAs (JacobsonSpace (tScheme p))
  have hwc : IsClosed ({w₀} : Set (pvT p).1) := by
    have hy : y.1 ∈ ((pvSite p).inclusion.map jV).base ⁻¹'
        closedPoints ((pvSite p).inclusion.obj (pvT p)) := by
      rw [((pvSite p).inclusion.map jV).isOpenEmbedding.preimage_closedPoints]; exact y.2
    exact hy
  set w : closedPoints (tScheme p) := ⟨w₀, hwc⟩ with hw
  have hwfin : Finite ((pvT p).1.residueField w₀) :=
    finite_residueField (tStructure p) w₀ hwc
  have hcardeq : Nat.card (V.1.residueField y.1) = Nat.card ((pvT p).1.residueField w₀) := by
    have : IsIso (((pvSite p).inclusion.map jV).residueFieldMap y.1) := inferInstance
    exact (Nat.card_congr (asIso (((pvSite p).inclusion.map jV).residueFieldMap y.1)
      |>.commRingCatIsoToRingEquiv.toEquiv)).symm
  have h1 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1 hfin).charpoly =
      (LAdicSheaf.rationalStalkFrobenius (pvSite p) (pvT p) ℓ (pvF p ℓ ρ hρ) w₀ hwfin).charpoly :=
    @LAdicSheaf.charpoly_rationalStalkFrobenius_inverseImage (pvSite p) ℓ inferInstance inferInstance inferInstance inferInstance V (pvT p) _ _ jV
    (pvF p ℓ ρ hρ) y.1 hfin hwfin hcardeq
  -- instances for the fibre
  letI : Fintype ((pvT p).1.residueField w₀) := Fintype.ofFinite _
  letI : Fintype (V.1.residueField y.1) := Fintype.ofFinite _
  haveI : CharP ((pvT p).1.residueField w₀) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w₀).hom.injective p
  set n := residueDegree (pvFmap jV) y.1 with hn
  have hcard : Fintype.card ((pvT p).1.residueField w₀) = p ^ n := by
    letI : Algebra (ZMod p) (V.1.residueField y.1) := (fieldToResidue (pvFmap jV) y.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := V.1.residueField y.1)
    rw [ZMod.card] at this
    rw [← Nat.card_eq_fintype_card, ← hcardeq, Nat.card_eq_fintype_card, this]
    rfl
  haveI hcl : IsClosedImmersion ((pvT p).1.fromSpecResidueField w₀) :=
    isClosed_singleton_iff_isClosedImmersion.mp hwc
  have h1B : (pvSite p).Contains (Spec (.of ((pvT p).1.residueField w₀))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((pvT p).1.fromSpecResidueField w₀) (pvT p).property
  have hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) h1B
  haveI : IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w₀) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)
    have : CompactSpace (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  haveI : IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((pvT p).1.fromSpecResidueField w₀)))
  let kbar := AlgebraicClosure ((pvT p).1.residueField w₀)
  have hstalk := higherDirectImageStalkInput_shriek (B := pvSite p) (ℓ := ℓ)
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (pvX p) (pvT p) (pvPi p) (pvComp p) (tStructure p) w hB kbar p n hcard
  haveI := pvFibre_finiteDimensional (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ w hB kbar jw
  have h2 := hjw (pvL p ℓ ρ hρ) 1
  beta_reduce at h2
  rw [h1]
  unfold pvF
  rw [h2]
  haveI := pvFibre_finiteDimensional (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ w hB kbar jw
  rw [LinearMap.charpoly_natDegree]
  exact pvFibre_finrank_two (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar jw

set_option synthInstance.maxHeartbeats 400000 in
/-- **rank two**: if `F|_V = (R¹π_! 𝓛)|_V` is isogenous to the sheaf of a continuous
representation `σ : π₁(V, x) → GL_r(ℚ_ℓ)`, then `r = 2`.  Proof: for a closed point `y` of `V`, the
characteristic polynomials of `σ(F_y)` and of Frobenius on the stalk agree
(`charpoly_rationalStalkEnd_of_isogeny`, `charpoly_rationalStalkFrobenius_representationSheaf_eq`), the
former has degree `r`, the latter degree two (`pvF_stalk_charpoly_natDegree`). -/
theorem pvF_lisse_rank_two (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p) [IsNoetherian V.1]
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [ConnectedSpace V.1] (hlft : LocallyOfFiniteType (pvFmap jV))
    (x : GeometricPoint V.1) {r : ℕ}
    (σ : EtaleFundamentalGroup V.1 x →* GL (Fin r) ℚ_[ℓ]) (hσ : Continuous σ)
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶ LAdicSheaf.representationSheaf (pvSite p) V x σ hσ)
    (ψ' : LAdicSheaf.representationSheaf (pvSite p) V x σ hσ ⟶ LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ))
    (N : ℕ) (h₁ : φ ≫ ψ' = (ℓ ^ N) • 𝟙 _) (h₂ : ψ' ≫ φ = (ℓ ^ N) • 𝟙 _) : r = 2 := by
  haveI : Nonempty V.1 := ConnectedSpace.toNonempty
  haveI : CompactSpace V.1 := inferInstance
  obtain ⟨y, -, hy⟩ := IsClosed.exists_closed_singleton (X := V.1) isClosed_univ Set.univ_nonempty
  have hfin := finite_residueField (pvFmap jV) y hy
  have h1 := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (pvSite p) V ℓ φ ψ' N h₁ h₂
    (Stacks.Frobenius.frobeniusPointHom V.1 y)
  have h2 := charpoly_rationalStalkFrobenius_representationSheaf_eq (pvSite p) V x (pvFmap jV)
    σ hσ ⟨y, hy⟩
  have h3 := pvF_stalk_charpoly_natDegree (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow
    hFrob hℓ V jV hop hlft ⟨y, hy⟩
  have h4 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y hfin).charpoly =
      ((σ (geometricFrobeniusFamily (pvFmap jV) x ⟨y, hy⟩) : GL (Fin r) ℚ_[ℓ]) :
        Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly := h1.trans h2
  rw [h4, Matrix.charpoly_natDegree_eq_dim] at h3
  simpa using h3

/-- Isogenies compose: `X ⇄ Y` of degree `a` and `Y ⇄ Z` of degree `b` give `X ⇄ Z` of degree `a * b`. -/
theorem isogeny_trans {C : Type*} [Category C] [Preadditive C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (f' : Y ⟶ Z) (g' : Z ⟶ Y) (a b : ℕ) (h₁ : f ≫ g = a • 𝟙 X) (h₂ : g ≫ f = a • 𝟙 Y)
    (h₁' : f' ≫ g' = b • 𝟙 Y) (h₂' : g' ≫ f' = b • 𝟙 Z) :
    (f ≫ f') ≫ (g' ≫ g) = (a * b) • 𝟙 X ∧ (g' ≫ g) ≫ (f ≫ f') = (a * b) • 𝟙 Z := by
  constructor
  · rw [Category.assoc, ← Category.assoc f', h₁', Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₁, smul_smul, mul_comm]
  · rw [Category.assoc, ← Category.assoc g, h₂, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₂', smul_smul]

set_option maxHeartbeats 200000 in
/-- (sorried, own task) `F|_V` is isogenous to the sheaf of a continuous rank-two representation
`σ` of `π₁(V, x)`: `exists_representationSheaf_isogeny_of_isLisse` plus `rank H¹_c(fibre) = 2`
(Euler characteristic of the fibre `𝔸¹∖{0,1,r}`-type curve with Kummer coefficients) and the
comparison of `representationSheaf` with `restrictScalarsRepCoefficientSheaf` for `E = ℚ_ℓ`. -/
theorem pvF_lisseRep (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p) [IsNoetherian V.1]
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [ConnectedSpace V.1] (hlft : LocallyOfFiniteType (pvFmap jV)) (G : LAdicSheaf (pvSite p) V ℓ) (hG : G.IsLisse)
    (φ₀ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶ G) (ψ₀ : G ⟶ LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ))
    (N₀ : ℕ) (h₀₁ : φ₀ ≫ ψ₀ = (ℓ ^ N₀) • 𝟙 _) (h₀₂ : ψ₀ ≫ φ₀ = (ℓ ^ N₀) • 𝟙 _) :
    ∃ (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
      (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ)),
      ∃ (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
      (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ),
      φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _ := by
  obtain ⟨x⟩ : Nonempty (GeometricPoint V.1) := by
    obtain ⟨v⟩ := (ConnectedSpace.toNonempty : Nonempty V.1)
    exact ⟨V.1.algClosedPoint v⟩
  obtain ⟨r, σ, hσ, φ₁, ψ₁, N₁, h₁₁, h₁₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := pvSite p) (X := V) (x := x)
      (F := G) hG
  -- compose the isogenies `F|_V ⇄ G ⇄ ℱ_σ`
  obtain ⟨φ, ψ', N, h₁, h₂⟩ : ∃ (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        LAdicSheaf.representationSheaf (pvSite p) V x σ hσ)
      (ψ' : LAdicSheaf.representationSheaf (pvSite p) V x σ hσ ⟶ LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ))
      (N : ℕ), φ ≫ ψ' = (ℓ ^ N) • 𝟙 _ ∧ ψ' ≫ φ = (ℓ ^ N) • 𝟙 _ := by
    obtain ⟨h₁, h₂⟩ := isogeny_trans φ₀ ψ₀ φ₁ ψ₁ _ _ h₀₁ h₀₂ h₁₁ h₁₂
    rw [← pow_add] at h₁ h₂
    exact ⟨_, _, _, h₁, h₂⟩
  obtain rfl : r = 2 := pvF_lisse_rank_two (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ V jV hop hlft x σ hσ φ ψ' N h₁ h₂
  have hres : ∀ (σ' : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ]),
      restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ' = σ' := by
    intro σ'
    ext g i j
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j, l'⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain rfl : l = 0 := Subsingleton.elim _ _
    obtain rfl : l' = 0 := Subsingleton.elim _ _
    have e : ∀ i : Fin 2, finProdFinEquiv (i, (0 : Fin 1)) = i := fun i => by
      ext; simp [finProdFinEquiv]
    have h := restrictScalarsMatrix_apply (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) (σ' g).val i 0 j 0
    rw [restrictScalarsRep_val, h, e, e]
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr]
  have key : ∀ (σ2 : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ]) (h2 : Continuous σ2),
      σ2 = σ →
      ∃ (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶ LAdicSheaf.representationSheaf (pvSite p) V x σ2 h2)
        (ψ : LAdicSheaf.representationSheaf (pvSite p) V x σ2 h2 ⟶ LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ))
        (N : ℕ), φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _ := by
    rintro σ2 h2 rfl
    exact ⟨φ, ψ', N, h₁, h₂⟩
  have hσ' : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ) := by
    rw [hres]; exact hσ
  exact ⟨x, σ, hσ', key _ hσ' (hres σ)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 200000 in
/-- **Weight `≤ 1` for the fibre `H¹_c`**: every complex eigenvalue of the Frobenius of `κ(w)` on
`H¹_c` of the fibre of `π` over a closed point `w` has norm `≤ p^{n/2}` (Weil II, `weightBound`, after
replacing the restricted Kummer sheaf by an isogenous representation sheaf of finite order). -/
theorem pvFibre_weight_le (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (ι : ℚ_[ℓ] →+* ℂ)
    (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (n : ℕ) [CharP ((pvT p).1.residueField w.1) p]
    (hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ n)
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)))
    [FiniteDimensional ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw)] (z : ℂ)
    (hz : ((((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom).charpoly).map ι).IsRoot z) :
    ‖z‖ ≤ Real.sqrt ((p : ℝ) ^ n) := by
  classical
  obtain ⟨hconn, -, -, -⟩ := pv_fibre_geometry (p := p) w
  haveI := hconn
  set Y := ((pvSite p).inclusion.map (pvPi p)).fiber w.1 with hY
  haveI : Nonempty Y := hconn.toNonempty
  let x : GeometricPoint Y := Y.algClosedPoint (Classical.arbitrary _)
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace
    (arrangementScheme (ZMod p)) (xBase p)
    (x.map (((pvSite p).inclusion.map (pvPi p)).fiberι w.1))
  let τ := pvFibreRep (ρ := ρ) w x t
  have hτ : Continuous τ :=
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous).comp
      (etaleFundamentalGroupMap (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) x).continuous
  let f : (pvSite p).obj Y hB ⟶ pvX p :=
    ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1)
  have s0 : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (pvL p ℓ ρ hρ)
      (LAdicSheaf.representationSheaf (pvSite p) (pvX p) (x.map f.hom)
        (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
        (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)) :=
    exists_basePoint_representationSheaf_isogeny (pvSite p) (pvX p) t ρ hρ
  have s1 := exists_inverseImage_representationSheaf_isogeny (ℓ := ℓ) (pvSite p) f x
    (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
    (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous)
  have hG : LAdicSheaf.Isogenous (ℓ := ℓ) (pvSite p) (LAdicSheaf.inverseImage f (pvL p ℓ ρ hρ))
      (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) :=
    (s0.inverseImage f).trans s1
  obtain ⟨φ, ψ, N, h₁, h₂⟩ := hG
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hpow' : ∀ g' : EtaleFundamentalGroup Y x,
      ((τ g' : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1 := fun g' =>
    hpow _
  have hW := (LAdicSheaf.weightBound (k := (pvT p).1.residueField w.1) (pvSite p) ℓ kbar p n hcard
    hℓ ((pvSite p).obj Y hB) (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw x τ hτ
    (fun ι' => hasDeligneConclusions_of_pow_eq_one _ p ι' (p - 1) hp1 τ hτ hpow')).1 1 ι
  haveI : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar
      (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ) ((1 : ℕ) : ℤ)) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_isogeny
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw
      kbar φ ψ N h₁ h₂ ((1 : ℕ) : ℤ)
  have hchar := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_isogeny
    (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
    (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar
    p n hcard φ ψ N h₁ h₂ ((1 : ℕ) : ℤ)
  have hz' : (((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p) ((pvSite p).obj Y hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.representationSheaf (pvSite p) ((pvSite p).obj Y hB) x τ hτ)
      ((1 : ℕ) : ℤ)).hom).charpoly.map ι).IsRoot z := by
    rw [hchar]; exact hz
  obtain ⟨w', hwi, hw⟩ := hW z hz'
  rw [hw.norm_eq, Real.sqrt_eq_rpow]
  push_cast
  refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ?_) ?_
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  · have : (w' : ℝ) ≤ 1 := by exact_mod_cast hwi
    linarith

set_option synthInstance.maxHeartbeats 400000 in
/-- (sorried leaf, own task) **Determinant of the fibre Frobenius**: the determinant of the Frobenius
of `κ(w)` on `H¹_c` of the `π`-fibre has complex norm `p^n` (weight `2` of `det`; e.g. from the Gauss sum
/ trace formula identities of `FibreDet.lean`, or Poincaré duality).  Needed for `pvFibre_pure`. -/
theorem pvFibre_norm_det (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (n : ℕ) [CharP ((pvT p).1.residueField w.1) p]
    (hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ n)
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)))
    [FiniteDimensional ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw)] :
    ‖ι (LinearMap.det ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom))‖ = (p : ℝ) ^ n := by
  classical
  have h2 := pvFibre_finrank_two (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar jw
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      have := Fintype.one_lt_card (α := (pvT p).1.residueField w.1)
      rw [hcard, h0] at this
      simp at this
    · exact h0
  have hdeg : residueDegree (tStructure p) w.1 = n := by
    letI : Algebra (ZMod p) ((tScheme p).residueField w.1) :=
      (fieldToResidue (tStructure p) w.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := (tScheme p).residueField w.1)
    rw [ZMod.card] at this
    have h3 : p ^ n = p ^ Module.finrank (ZMod p) ((tScheme p).residueField w.1) := by
      rw [← hcard]; convert this
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h3).symm
  obtain ⟨r, hr, hrw⟩ := exists_tPt_eq (p := p) hn w hdeg
  obtain ⟨a⟩ : Nonempty (GaloisField p n →ₐ[ZMod p] GaloisField p (2 * n)) := by
    rw [FiniteField.nonempty_algHom_iff_finrank_dvd, GaloisField.finrank p (by omega),
      GaloisField.finrank p (by omega)]
    exact Dvd.intro_left 2 rfl
  set φ : GaloisField p n →+* GaloisField p (2 * n) := a.toRingHom with hφ
  have hr' : φ r * (φ r - 1) ≠ 0 := by
    intro h
    apply hr
    apply φ.injective
    rw [map_mul, map_sub, map_one, map_zero]; exact h
  have hr0 : r ≠ 0 := fun h => hr (by simp [h])
  have hr1 : r ≠ 1 := fun h => hr (by simp [h])
  have e1 := pvFibre_trace_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar n hcard jw hn dvd_rfl r hr (by rw [hrw])
  have e2 := pvFibre_trace_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar n hcard jw (N := 2 * n) (by omega) (Dvd.intro_left 2 rfl) (φ r) hr'
    (by rw [tPt_map φ r hr hr', hrw])
  rw [Nat.div_self (by omega)] at e1
  rw [Nat.mul_div_cancel _ (by omega : 0 < n)] at e2
  rw [pow_one] at e1
  have hκ : ‖Assembly.liftChar ψ n r * Assembly.liftChar χ n (1 - r)‖ = 1 := by
    rw [norm_mul, norm_apply_eq_one hr0, norm_apply_eq_one (sub_ne_zero.2 hr1.symm), one_mul]
  have hκ2 : Assembly.liftChar ψ (2 * n) (φ r) * Assembly.liftChar χ (2 * n) (1 - φ r) =
      (Assembly.liftChar ψ n r * Assembly.liftChar χ n (1 - r)) ^ 2 := by
    have e1 : Assembly.liftChar ψ (2 * n) (φ r) = Assembly.liftChar ψ n r ^ 2 :=
      liftChar_two_mul_map ψ hn φ r hr0
    have e2 : Assembly.liftChar χ (2 * n) (φ (1 - r)) = Assembly.liftChar χ n (1 - r) ^ 2 :=
      liftChar_two_mul_map χ hn φ (1 - r) (sub_ne_zero.2 hr1.symm)
    rw [map_sub, map_one] at e2
    rw [mul_pow, e1, e2]
  rw [hκ2] at e2
  rw [neg_mul] at e1 e2
  exact norm_det_of_trace_fibreSum ι h2 _ χ hχ hn r hr0 hr1 φ _ hκ e1 e2

set_option synthInstance.maxHeartbeats 400000 in
/-- (sorried leaf, own task) **Purity of the fibre `H¹_c`**: for a closed point `w` of `T'` of degree
`n` over `𝔽_p`, every complex eigenvalue of the geometric Frobenius of `κ(w)` on `H¹_c` of the fibre
`π⁻¹(w)` with Kummer coefficients has absolute value `p^{n/2}`.  Proof: dimension two, `H⁰_c = H²_c = 0`,
weights `≤ 1` by `fibre_weight_bound` (Weil II) and `≥ 1` by Poincaré duality with
the injectivity of `H¹_c → H¹` (`FibreH1Data`, `FibreH1Data.norm_eq`, FibreSheafPurity.lean) or the
determinant (`norm_eq_of_norm_det`), after comparing the fibre of `pvPi` over `w` in `pvSite` with the
fibre family of `FibreSheaf` (the Kummer sheaf there is the same `ℱ_ρ` of `exists_kummerSheaf`;
independence of site and of the compactification). -/
theorem pvFibre_pure (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) (w : closedPoints (tScheme p))
    (hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w.1))
    [IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w.1)]
    [LocallyOfFiniteType (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [QuasiCompact (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)]
    [Fintype ((pvT p).1.residueField w.1)] (kbar : Type) [Field kbar]
    [Algebra ((pvT p).1.residueField w.1) kbar] [IsAlgClosure ((pvT p).1.residueField w.1) kbar]
    (n : ℕ) [CharP ((pvT p).1.residueField w.1) p]
    (hcard : Fintype.card ((pvT p).1.residueField w.1) = p ^ n)
    (jw : CompactificationOf (Over.mk (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1)))
    [FiniteDimensional ℚ_[ℓ] (pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw)] (z : ℂ)
    (hz : (((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom.charpoly).map ι).IsRoot z) :
    ‖z‖ = Real.sqrt ((p : ℝ) ^ n) := by
  have h2 := pvFibre_finrank_two (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar jw
  set V := pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw
  set F := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p n hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom with hF
  have hle := fun z => pvFibre_weight_le (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hpow ι hℓ w hB kbar n hcard jw z
  have hdet := pvFibre_norm_det (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar n hcard jw
  let b := Module.finBasisOfFinrankEq ℚ_[ℓ] V h2
  have e1 : (LinearMap.toMatrix b b F).charpoly = F.charpoly := LinearMap.charpoly_toMatrix F b
  have e2 : (LinearMap.toMatrix b b F).det = LinearMap.det F := LinearMap.det_toMatrix b F
  have := norm_eq_of_norm_det ι (LinearMap.toMatrix b b F) (Real.sqrt ((p : ℝ) ^ n)) (Real.sqrt_nonneg _)
    (fun z hz => hle z (by rw [← e1]; exact hz))
    (by rw [e2, hdet, Real.sq_sqrt (by positivity)]) z (by rw [e1]; exact hz)
  exact this

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **Stalk purity of `F|_V`**: for every closed point `y` of an open `V ⊆ T'`,
every complex eigenvalue of the geometric Frobenius of `κ(y)` on the rational stalk of
`F|_V = (R¹π_! 𝓛)|_V` at `y` has absolute value `p^{deg y / 2}`.  Proof: the stalk of `F|_V` at `y` is the
stalk of `F` at `w = jV y` (equal residue fields), which is `H¹_c` of the fibre `π⁻¹(w)`
(`HigherDirectImageStalkInput`, as in `Rep.lean` `exists_rep_charpoly_fibre`), pure of weight one by
`pvFibre_pure`. -/
theorem pvF_stalk_pure (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (hlft : LocallyOfFiniteType (pvFmap jV)) (y : closedPoints V.1)
    (z : ℂ)
    (hz : (((LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1
      (finite_residueField (pvFmap jV) y.1 y.2)).charpoly).map ι).IsRoot z) :
    ‖z‖ = Real.sqrt ((p : ℝ) ^ residueDegree (pvFmap jV) y.1) := by
  classical
  haveI := hlft
  have hfin := finite_residueField (pvFmap jV) y.1 y.2
  -- the image point
  set w₀ : (pvT p).1 := ((pvSite p).inclusion.map jV).base y.1 with hw₀
  haveI : IsOpenImmersion ((pvSite p).inclusion.map jV) := hop
  haveI : JacobsonSpace ((pvSite p).inclusion.obj (pvT p)) :=
    inferInstanceAs (JacobsonSpace (tScheme p))
  have hwc : IsClosed ({w₀} : Set (pvT p).1) := by
    have hy : y.1 ∈ ((pvSite p).inclusion.map jV).base ⁻¹'
        closedPoints ((pvSite p).inclusion.obj (pvT p)) := by
      rw [((pvSite p).inclusion.map jV).isOpenEmbedding.preimage_closedPoints]; exact y.2
    exact hy
  set w : closedPoints (tScheme p) := ⟨w₀, hwc⟩ with hw
  have hwfin : Finite ((pvT p).1.residueField w₀) :=
    finite_residueField (tStructure p) w₀ hwc
  have hcardeq : Nat.card (V.1.residueField y.1) = Nat.card ((pvT p).1.residueField w₀) := by
    have : IsIso (((pvSite p).inclusion.map jV).residueFieldMap y.1) := inferInstance
    exact (Nat.card_congr (asIso (((pvSite p).inclusion.map jV).residueFieldMap y.1)
      |>.commRingCatIsoToRingEquiv.toEquiv)).symm
  have h1 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1 hfin).charpoly =
      (LAdicSheaf.rationalStalkFrobenius (pvSite p) (pvT p) ℓ (pvF p ℓ ρ hρ) w₀ hwfin).charpoly :=
    @LAdicSheaf.charpoly_rationalStalkFrobenius_inverseImage (pvSite p) ℓ inferInstance inferInstance inferInstance inferInstance V (pvT p) _ _ jV
    (pvF p ℓ ρ hρ) y.1 hfin hwfin hcardeq
  -- instances for the fibre
  letI : Fintype ((pvT p).1.residueField w₀) := Fintype.ofFinite _
  letI : Fintype (V.1.residueField y.1) := Fintype.ofFinite _
  haveI : CharP ((pvT p).1.residueField w₀) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w₀).hom.injective p
  set n := residueDegree (pvFmap jV) y.1 with hn
  have hcard : Fintype.card ((pvT p).1.residueField w₀) = p ^ n := by
    letI : Algebra (ZMod p) (V.1.residueField y.1) := (fieldToResidue (pvFmap jV) y.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := V.1.residueField y.1)
    rw [ZMod.card] at this
    rw [← Nat.card_eq_fintype_card, ← hcardeq, Nat.card_eq_fintype_card, this]
    rfl
  haveI hcl : IsClosedImmersion ((pvT p).1.fromSpecResidueField w₀) :=
    isClosed_singleton_iff_isClosedImmersion.mp hwc
  have h1B : (pvSite p).Contains (Spec (.of ((pvT p).1.residueField w₀))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((pvT p).1.fromSpecResidueField w₀) (pvT p).property
  have hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) h1B
  haveI : IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w₀) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)
    have : CompactSpace (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  haveI : IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((pvT p).1.fromSpecResidueField w₀)))
  let kbar := AlgebraicClosure ((pvT p).1.residueField w₀)
  have hstalk := higherDirectImageStalkInput_shriek (B := pvSite p) (ℓ := ℓ)
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (pvX p) (pvT p) (pvPi p) (pvComp p) (tStructure p) w hB kbar p n hcard
  haveI := pvFibre_finiteDimensional (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ w hB kbar jw
  have h2 := hjw (pvL p ℓ ρ hρ) 1
  beta_reduce at h2
  rw [h1] at hz
  unfold pvF at hz
  rw [h2] at hz
  exact pvFibre_pure (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ w hB kbar n
    hcard jw z hz

/-- For `d = 1` the restriction of scalars of a representation is the representation itself. -/
lemma restrictScalarsRep_singleton {G : Type*} [Monoid G] (σ' : G →* GL (Fin 2) ℚ_[ℓ]) :
    restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ' = σ' := by
  ext g i j
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l'⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain rfl : l = 0 := Subsingleton.elim _ _
  obtain rfl : l' = 0 := Subsingleton.elim _ _
  have e : ∀ i : Fin 2, finProdFinEquiv (i, (0 : Fin 1)) = i := fun i => by
    ext; simp [finProdFinEquiv]
  have h := restrictScalarsMatrix_apply (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) (σ' g).val i 0 j 0
  rw [restrictScalarsRep_val, h, e, e]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Purity**: every Frobenius eigenvalue of `σ` at a closed point `y` of
`V` has absolute value `p^{deg y / 2}`.  Proof: `σ` describes `F|_V` up to isogeny (`h₁ h₂`); the stalk
`F_y = H¹_c` of the fibre curve with Kummer coefficients, pure of weight one (FibreSheafPurity.lean
`exists_fibreH1Data` / `IsPureWeightOne`, tasks//), `charpoly` comparison
`FibreSheaf/Rep.lean` `exists_rep_charpoly_fibre`. -/
theorem pvF_pure (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ)
    (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
    (hlft : LocallyOfFiniteType (pvFmap jV)) :
    haveI := hlft
    DirichletWeylBound.CharSum.NoStableLine.PureHalf
      (pvFmap jV) x ℓ ι σ := by
  haveI := hlft
  intro y z hz
  have hfin := finite_residueField (pvFmap jV) y.1 y.2
  have h1 := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (pvSite p) V ℓ φ ψ N h₁ h₂
    (Stacks.Frobenius.frobeniusPointHom V.1 y.1)
  have h2 := charpoly_rationalStalkFrobenius_representationSheaf_eq (pvSite p) V x (pvFmap jV)
    (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ) hσ y
  have h3 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1 hfin).charpoly =
      ((σ (geometricFrobeniusFamily (pvFmap jV) x y) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly := by
    have := h1.trans h2
    rw [restrictScalarsRep_singleton] at this
    exact this
  exact pvF_stalk_pure (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ V jV hop
    hlft y z (by rw [h3]; exact hz)

/-- Two `2 × 2` matrices with the same characteristic polynomial have the same trace of every power. -/
lemma trace_pow_eq_of_charpoly_eq_fin_two {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K)
    (h : A.charpoly = B.charpoly) (k : ℕ) : Matrix.trace (A ^ k) = Matrix.trace (B ^ k) := by
  have ht : A.trace = B.trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h]
  have hd : A.det = B.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, h]
  have key : ∀ M : Matrix (Fin 2) (Fin 2) K, ∀ k : ℕ,
      M ^ (k + 2) = M.trace • M ^ (k + 1) - M.det • M ^ k := by
    intro M k
    have hM : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
          Matrix.one_apply] <;> ring
    calc M ^ (k + 2) = M ^ k * M ^ 2 := by rw [← pow_add]
      _ = _ := by rw [hM, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ =>
      simpa using ht
    | k + 2, ih =>
      rw [key A, key B, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, ih (k + 1) (by omega), ih k (by omega), ht, hd]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- **Stalk trace identity**: for a closed point `y` of `V ⊆ T'` of degree `m ∣ n` and
any `r ∈ 𝔽_{p^n} ∖ {0,1}` whose point of `T'` is `y` (i.e. an embedding `κ(y) → 𝔽_{p^n}`),
`|Tr σ(Frob_y^{n/m})| = |I_{χ_n}(r)|` (`fibreSum`).  Proof: `Tr σ(Frob_y^{n/m}) = -I(r)·κ` with `|κ| = 1`
(`fibre_finrank_trace_of_eq`, `exists_rep_charpoly_fibre`, comparison of the fibre of `π`
over `y` in `pvSite` with the fibre family; same comparison as `pvF_lisse_rank_two`, `pvF_stalk_pure`). -/
theorem pvF_stalk_eq (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ)
    (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
    (hsm : SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hgc : ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV ≫ tStructure p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))))
    (hqc : QuasiCompact ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hlft : LocallyOfFiniteType (pvFmap jV)) (y : closedPoints V.1) {n : ℕ} (hn : 1 ≤ n)
    (hdvd : residueDegree (pvFmap jV) y.1 ∣ n) (r : GaloisField p n) (hr : r * (r - 1) ≠ 0)
    (hy : (tPt r hr).1 = ((pvSite p).inclusion.map jV).base y.1) :
    ‖ι (Matrix.trace ((σ (geometricFrobeniusFamily (pvFmap jV) x y ^
      (n / residueDegree (pvFmap jV) y.1)) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ =
      ‖fibreSum (Assembly.liftChar χ n) r‖ := by
  classical
  haveI := hlft
  have hfin := finite_residueField (pvFmap jV) y.1 y.2
  -- the image point
  set w₀ : (pvT p).1 := ((pvSite p).inclusion.map jV).base y.1 with hw₀
  haveI : IsOpenImmersion ((pvSite p).inclusion.map jV) := hop
  haveI : JacobsonSpace ((pvSite p).inclusion.obj (pvT p)) :=
    inferInstanceAs (JacobsonSpace (tScheme p))
  have hwc : IsClosed ({w₀} : Set (pvT p).1) := by
    have hy : y.1 ∈ ((pvSite p).inclusion.map jV).base ⁻¹'
        closedPoints ((pvSite p).inclusion.obj (pvT p)) := by
      rw [((pvSite p).inclusion.map jV).isOpenEmbedding.preimage_closedPoints]; exact y.2
    exact hy
  set w : closedPoints (tScheme p) := ⟨w₀, hwc⟩ with hw
  have hwfin : Finite ((pvT p).1.residueField w₀) :=
    finite_residueField (tStructure p) w₀ hwc
  have hcardeq : Nat.card (V.1.residueField y.1) = Nat.card ((pvT p).1.residueField w₀) := by
    have : IsIso (((pvSite p).inclusion.map jV).residueFieldMap y.1) := inferInstance
    exact (Nat.card_congr (asIso (((pvSite p).inclusion.map jV).residueFieldMap y.1)
      |>.commRingCatIsoToRingEquiv.toEquiv)).symm
  have h1 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1 hfin).charpoly =
      (LAdicSheaf.rationalStalkFrobenius (pvSite p) (pvT p) ℓ (pvF p ℓ ρ hρ) w₀ hwfin).charpoly :=
    @LAdicSheaf.charpoly_rationalStalkFrobenius_inverseImage (pvSite p) ℓ inferInstance inferInstance inferInstance inferInstance V (pvT p) _ _ jV
    (pvF p ℓ ρ hρ) y.1 hfin hwfin hcardeq
  -- instances for the fibre
  letI : Fintype ((pvT p).1.residueField w₀) := Fintype.ofFinite _
  letI : Fintype (V.1.residueField y.1) := Fintype.ofFinite _
  haveI : CharP ((pvT p).1.residueField w₀) p :=
    charP_of_injective_ringHom (fieldToResidue (tStructure p) w₀).hom.injective p
  set m := residueDegree (pvFmap jV) y.1 with hm
  have hcard : Fintype.card ((pvT p).1.residueField w₀) = p ^ m := by
    letI : Algebra (ZMod p) (V.1.residueField y.1) := (fieldToResidue (pvFmap jV) y.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := V.1.residueField y.1)
    rw [ZMod.card] at this
    rw [← Nat.card_eq_fintype_card, ← hcardeq, Nat.card_eq_fintype_card, this]
    rfl
  haveI hcl : IsClosedImmersion ((pvT p).1.fromSpecResidueField w₀) :=
    isClosed_singleton_iff_isClosedImmersion.mp hwc
  have h1B : (pvSite p).Contains (Spec (.of ((pvT p).1.residueField w₀))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((pvT p).1.fromSpecResidueField w₀) (pvT p).property
  have hB : (pvSite p).Contains (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) h1B
  haveI : IsNoetherian (((pvSite p).inclusion.map (pvPi p)).fiber w₀) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)
    have : CompactSpace (((pvSite p).inclusion.map (pvPi p)).fiber w₀) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  haveI : IsSeparated (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w₀) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((pvSite p).inclusion.map (pvPi p))
      ((pvT p).1.fromSpecResidueField w₀)))
  let kbar := AlgebraicClosure ((pvT p).1.residueField w₀)
  have hstalk := higherDirectImageStalkInput_shriek (B := pvSite p) (ℓ := ℓ)
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (pvX p) (pvT p) (pvPi p) (pvComp p) (tStructure p) w hB kbar p m hcard
  haveI := pvFibre_finiteDimensional (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hℓ w hB kbar jw
  have h2 := hjw (pvL p ℓ ρ hρ) 1
  beta_reduce at h2
  -- charpoly of the stalk Frobenius over `V` equals that of `σ (Frob_y)` and of the fibre Frobenius
  have hσ1 := LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (pvSite p) V ℓ φ ψ N h₁ h₂
    (Stacks.Frobenius.frobeniusPointHom V.1 y.1)
  have hσ2 := charpoly_rationalStalkFrobenius_representationSheaf_eq (pvSite p) V x (pvFmap jV)
    (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ) hσ y
  have hσ3 : (LAdicSheaf.rationalStalkFrobenius (pvSite p) V ℓ
      (LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) y.1 hfin).charpoly =
      ((σ (geometricFrobeniusFamily (pvFmap jV) x y) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly := by
    have := hσ1.trans hσ2
    rw [restrictScalarsRep_singleton] at this
    exact this
  rw [h1] at hσ3
  unfold pvF at hσ3
  rw [h2] at hσ3
  have h2' := pvFibre_finrank_two (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ
    w hB kbar jw
  set Vf := pvFibreH1c (ρ := ρ) (hρ := hρ) w.1 hB kbar jw
  set F := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (pvT p).1.residueField w.1) (pvSite p)
      ((pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB) ℓ
      (((pvSite p).inclusion.map (pvPi p)).fiberToSpecResidueField w.1) jw kbar p m hcard
      (LAdicSheaf.inverseImage
        (ObjectProperty.homMk (((pvSite p).inclusion.map (pvPi p)).fiberι w.1) :
          (pvSite p).obj (((pvSite p).inclusion.map (pvPi p)).fiber w.1) hB ⟶ pvX p) (pvL p ℓ ρ hρ)) 1).hom
    with hF
  let b := Module.finBasisOfFinrankEq ℚ_[ℓ] Vf h2'
  have e1 : (LinearMap.toMatrix b b F).charpoly = F.charpoly := LinearMap.charpoly_toMatrix F b
  set M : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
    ((σ (geometricFrobeniusFamily (pvFmap jV) x y) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
    with hM
  have htr := trace_pow_eq_of_charpoly_eq_fin_two M (LinearMap.toMatrix b b F)
    (by rw [e1]; exact hσ3.symm) (n / m)
  have hdvd' : m ∣ n := hdvd
  have hbr := pvFibre_trace_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ w hB
    kbar m hcard jw hn hdvd' r hr hy
  have hpowM : ((σ (geometricFrobeniusFamily (pvFmap jV) x y ^ (n / m)) : GL (Fin 2) ℚ_[ℓ]) :
      Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = M ^ (n / m) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have htr2 : Matrix.trace (LinearMap.toMatrix b b F ^ (n / m)) =
      LinearMap.trace ℚ_[ℓ] Vf (F ^ (n / m)) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b]
    exact congrArg Matrix.trace (map_pow (LinearMap.toMatrixAlgEquiv b) F (n / m)).symm
  have hr0 : r ≠ 0 := left_ne_zero_of_mul hr
  have hr1 : r ≠ 1 := fun h => hr (by simp [h])
  rw [hpowM, htr, htr2, hbr, norm_mul, norm_neg, norm_mul, norm_apply_eq_one hr0,
    norm_apply_eq_one (sub_ne_zero.2 hr1.symm), one_mul, one_mul]

open scoped Classical in
/-- **Stalk trace identity, summed**: for `V ⊆ T'` open, the point sum
`Σ_{y closed, deg y ∣ n} deg y · |Tr σ(Frob_y^{n/deg y})|²` equals `Σ_{r ∈ S_n} |I_{χ_n}(r)|²` where
`S_n ⊆ 𝔽_{p^n} ∖ {0,1}` is the set of `r` whose point of `T'(𝔽_{p^n})` lies in `V`, so that all but at most
`D` (= total degree of the finite closed set `T' ∖ V`) values of `r ≠ 0, 1` are in `S_n`.
Proof: `Tr σ(Frob_y) = −κ(y)·I(y)` with `|κ(y)| = 1` (`fibre_finrank_trace`, comparison of the
fibre of `π` over `y` in `pvSite` with the fibre family; `|Tr σ(F^{n/m})|` is Galois invariant), then regroup
closed points of degree `m ∣ n` with their `m` embeddings `κ(y) → 𝔽_{p^n}` as in `Sheaf/PointSum.lean`
(`natCard_kerPt_fibre`) for `T'`. -/
theorem pvF_frobSum_eq (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ)
    (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
    (hsm : SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hgc : ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV ≫ tStructure p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))))
    (hqc : QuasiCompact ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hlft : LocallyOfFiniteType (pvFmap jV)) :
    haveI := hlft
    ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ S : Finset (GaloisField p n),
      S ⊆ Finset.univ.filter (fun r : GaloisField p n => r ≠ 0 ∧ r ≠ 1) ∧
      (Finset.univ.filter (fun r : GaloisField p n => r ≠ 0 ∧ r ≠ 1) \ S).card ≤ D ∧
      DirichletWeylBound.CharSum.NoStableLine.frobSum (pvFmap jV) x
          (fun g => ‖ι (Matrix.trace ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2) n =
        ∑ r ∈ S, ‖fibreSum (Assembly.liftChar χ n) r‖ ^ 2 := by
  classical
  haveI := hlft
  haveI := hop
  set j : V.1 ⟶ tScheme p := (pvSite p).inclusion.map jV with hj
  have hfin : {z : closedPoints (tScheme p) | z.1 ∉ Set.range j.base}.Finite := by
    obtain ⟨v⟩ : Nonempty V.1 := ConnectedSpace.toNonempty
    have hC : IsClosed ((Set.range j.base)ᶜ : Set (PrimeSpectrum (tRing p))) :=
      j.isOpenEmbedding.isOpen_range.isClosed_compl
    have h0 : (⟨⊥, inferInstance⟩ : PrimeSpectrum (tRing p)) ∉
        (Set.range j.base)ᶜ := by
      intro h
      apply h
      have hle : (⟨⊥, inferInstance⟩ : PrimeSpectrum (tRing p)) ≤ j.base v := bot_le
      exact (PrimeSpectrum.le_iff_specializes _ _ |>.1 hle).mem_open
        j.isOpenEmbedding.isOpen_range ⟨v, rfl⟩
    exact (PrimeSpectrum.finite_closedPoints_of_isClosed_not_generic _ hC h0).1.preimage
      (f := fun z : closedPoints (tScheme p) => (z.1 : PrimeSpectrum (tRing p)))
      (fun a _ b _ h => Subtype.ext h)
  obtain ⟨D, hD⟩ := tPoints_regroup j hfin
  refine ⟨D, fun n hn => ?_⟩
  obtain ⟨S, hS, hcard, hsum⟩ := hD n hn
  refine ⟨S, hS, hcard, ?_⟩
  unfold DirichletWeylBound.CharSum.NoStableLine.frobSum
  refine hsum
    (fun y => ‖ι (Matrix.trace ((σ (geometricFrobeniusFamily (pvFmap jV) x y ^
      (n / residueDegree (pvFmap jV) y.1)) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2)
    (fun r => ‖fibreSum (Assembly.liftChar χ n) r‖ ^ 2) ?_
  intro y r hr _ hy hdvd
  have := pvF_stalk_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ V jV hop x σ hσ
    φ ψ N h₁ h₂ hsm hgc hqc hlft y hn hdvd r hr hy
  show ‖_‖ ^ 2 = ‖_‖ ^ 2
  rw [this]

/-- **Second moment** (V3 bridge): `Σ_{V(𝔽_{p^n})} |Tr σ(F)|² = p^{2n} + O(p^{3n/2})`, from the summed
stalk identity `pvF_frobSum_eq` and the exact second moment `fibre_second_moment`
(`abs_sum_fibreSum_sq_sub_le`). -/
theorem pvF_secondMoment (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ)
    (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
    (hsm : SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hgc : ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV ≫ tStructure p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))))
    (hqc : QuasiCompact ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hlft : LocallyOfFiniteType (pvFmap jV)) :
    haveI := hlft
    DirichletWeylBound.CharSum.NoStableLine.SecondMomentBound
      (pvFmap jV) x ℓ ι σ := by
  classical
  obtain ⟨D, hD⟩ := pvF_frobSum_eq (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ
    V jV hop x σ hσ φ ψ N h₁ h₂ hsm hgc hqc hlft
  refine ⟨5 + 4 * D, fun n hn => ?_⟩
  obtain ⟨S, hS, hSD, hsum⟩ := hD n hn
  rw [hsum]
  have hcard : (Fintype.card (GaloisField p n) : ℝ) = (p : ℝ) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]; push_cast; rfl
  have key := DirichletWeylBound.CharSum.abs_sum_fibreSum_sq_sub_le (Assembly.liftChar χ n)
    (DirichletWeylBound.CharSum.liftChar_ne_one χ hχ n)
    (fun r h0 h1 => by
      rw [hcard]
      exact DirichletWeylBound.CharSum.norm_fibreSum_liftChar_le χ hχ hn h0 h1) D S hS hSD
  rw [hcard] at key
  have hs : (1 : ℝ) ≤ Real.sqrt p ^ n := one_le_pow₀ (by
    rw [Real.one_le_sqrt]; exact_mod_cast (Fact.out : p.Prime).one_le)
  have hq : (p : ℝ) ^ n = Real.sqrt p ^ (2 * n) := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  have e2 : (p : ℝ) ^ (2 * n) = ((p : ℝ) ^ n) ^ 2 := by rw [pow_mul']
  rw [e2]
  refine key.trans ?_
  have : (p : ℝ) ^ n ≤ Real.sqrt p ^ (3 * n) := by
    rw [hq]; exact pow_le_pow_right₀ (by
      rw [Real.one_le_sqrt]; exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
  have hc : (0 : ℝ) ≤ 5 + 4 * D := by positivity
  push_cast
  exact mul_le_mul_of_nonneg_left this hc

/-- The open immersion `T' ⟶ 𝔸¹_{𝔽_p}` (`T' = D(X(X-1))`). -/
def tToA1 (p : ℕ) [Fact p.Prime] : tScheme p ⟶ Spec (.of (Polynomial (ZMod p))) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod p)) (tRing p)))

instance (p : ℕ) [Fact p.Prime] : IsOpenImmersion (tToA1 p) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial (ZMod p)) (Localization.Away
      ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1)))))))

theorem tToA1_comp (p : ℕ) [Fact p.Prime] : tToA1 p ≫ Spec.map (CommRingCat.ofHom
    (algebraMap (ZMod p) (Polynomial (ZMod p)))) = tStructure p := by
  rw [tStructure, tToA1, ← Spec.map_comp]
  congr 1

/-- (V3, reduced to the abstract theorem `noStableLine_of_pure_secondMoment` and the two bridges
`pvF_pure`, `pvF_secondMoment`) no line of `ℚ_ℓ²` is stable under the geometric
fundamental group of `V` acting through `σ`, where `σ` describes `F|_V`. -/
theorem pvF_noStableLine (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p)
    (V : (pvSite p).Scheme) (jV : V ⟶ pvT p)
    (hop : IsOpenImmersion ((pvSite p).inclusion.map jV))
    [IsNoetherian V.1] [ConnectedSpace V.1]
    (x : GeometricPoint V.1) (σ : EtaleFundamentalGroup V.1 x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (φ : LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ) ⟶
        (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf)
    (ψ : (restrictScalarsRepCoefficientSheaf (pvSite p) V x (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ hσ).toLAdicSheaf ⟶
        LAdicSheaf.inverseImage jV (pvF p ℓ ρ hρ)) (N : ℕ)
    (h₁ : φ ≫ ψ = (ℓ ^ N) • 𝟙 _) (h₂ : ψ ≫ φ = (ℓ ^ N) • 𝟙 _)
    (hsm : SmoothOfRelativeDimension 1 ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hgc : ConnectedSpace ↥(Limits.pullback ((pvSite p).inclusion.map jV ≫ tStructure p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))))
    (hqc : QuasiCompact ((pvSite p).inclusion.map jV ≫ tStructure p))
    (hlft : LocallyOfFiniteType (pvFmap jV)) :
    ∀ L : Submodule ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]), Module.finrank ℚ_[ℓ] L = 1 →
      ∃ h ∈ (etaleFundamentalGroupMap (pvFmap jV) x).toMonoidHom.ker,
        ∃ w ∈ L, matrixRepresentation σ h w ∉ L := by
  have hpure := pvF_pure (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ V jV hop
    x σ hσ φ ψ N h₁ h₂ hlft
  have hmom := pvF_secondMoment (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ
    V jV hop x σ hσ φ ψ N h₁ h₂ hsm hgc hqc hlft
  haveI := hop
  exact @DirichletWeylBound.CharSum.NoStableLine.noStableLine_of_pure_secondMoment p _ V.1 _
    (pvFmap jV) hlft x ℓ _ hqc hsm hgc ((pvSite p).inclusion.map jV ≫ tToA1 p) inferInstance
    (by rw [Category.assoc, tToA1_comp p]) hℓ ι σ hσ hpure hmom

/-- (I2a) existence of the geometric excision data (constructibility of `F`, Tag 0GL0, via the lisse
locus, and the complement of a dense open of the curve `T'` is finite). -/
theorem exists_pvOpenClosed (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) : Nonempty (PVOpenClosed p ℓ ρ hρ) := by
  obtain ⟨V, jV, hN, hop, hne, G, hG, φ₀, ψ₀, N₀, h₀₁, h₀₂⟩ := pv_exists_lisse_open (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ)
  set f : V.1 ⟶ tScheme p := (pvSite p).inclusion.map jV with hf
  set C : Set (PrimeSpectrum (tRing p)) := (Set.range f.base)ᶜ with hC
  have hCc : IsClosed C := (f.isOpenEmbedding.isOpen_range).isClosed_compl
  have h0 : (⟨⊥, inferInstance⟩ : PrimeSpectrum (tRing p)) ∉ C := by
    obtain ⟨v⟩ := hne
    intro hC0
    refine hC0 ?_
    have hsp : (⟨⊥, inferInstance⟩ : PrimeSpectrum (tRing p)) ⤳ f.base v :=
      PrimeSpectrum.le_iff_specializes _ _ |>.1 bot_le
    exact hsp.mem_open f.isOpenEmbedding.isOpen_range ⟨v, rfl⟩
  obtain ⟨hfin, hcl⟩ := PrimeSpectrum.finite_closedPoints_of_isClosed_not_generic C hCc h0
  let I : Ideal (tRing p) := PrimeSpectrum.vanishingIdeal C
  let iZm : Spec (.of (tRing p ⧸ I)) ⟶ tScheme p :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hiZ : IsClosedImmersion iZm := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hrange : Set.range iZm.base = C := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = C
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hCc.closure_eq]
  have hZc : (pvSite p).Contains (Spec (.of (tRing p ⧸ I))) :=
    Scheme.size_lt_of_isClosedImmersion iZm (pvT p).2
  have hinj : Function.Injective iZm.base := hiZ.isClosedEmbedding.injective
  have hZfin : Finite (Spec (.of (tRing p ⧸ I))).carrier := by
    haveI : Finite C := hfin.to_subtype
    exact Finite.of_injective (fun z => (⟨iZm.base z, hrange ▸ ⟨z, rfl⟩⟩ : C))
      (fun a b h => hinj (congrArg Subtype.val h))
  haveI : T1Space (Spec (.of (tRing p ⧸ I))).carrier :=
    ⟨fun z => by
      have : ({z} : Set _) = iZm.base ⁻¹' {iZm.base z} := by
        ext w; exact hinj.eq_iff.symm
      rw [this]
      exact (hcl _ (hrange ▸ ⟨z, rfl⟩)).preimage iZm.base.hom.continuous⟩
  haveI : DiscreteTopology (Spec (.of (tRing p ⧸ I))).carrier := inferInstance
  obtain ⟨hconn, hsm, hgc⟩ := pv_open_geometry (p := p) V jV hop hne
  haveI := hconn
  obtain ⟨x, σ, hσ, φ, ψ', N, h₁, h₂⟩ := pvF_lisseRep (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ V jV hop
    (by haveI := hop; exact (inferInstance : LocallyOfFiniteType ((pvSite p).inclusion.map jV ≫ tStructure p))) G hG φ₀ ψ₀ N₀ h₀₁ h₀₂
  haveI hqc : QuasiCompact ((pvSite p).inclusion.map jV ≫ tStructure p) := by
    haveI : CompactSpace ((pvSite p).inclusion.obj V) := hN.toCompactSpace
    haveI : QuasiSeparatedSpace (Spec (.of (ZMod p))) := inferInstance
    exact quasiCompact_of_compactSpace _
  have hirr := pvF_noStableLine (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ V jV hop x σ hσ φ ψ' N h₁ h₂ hsm hgc hqc
    (by haveI := hop; exact (inferInstance : LocallyOfFiniteType ((pvSite p).inclusion.map jV ≫ tStructure p)))
  refine ⟨{ U := V, Z := ⟨_, hZc⟩, jU := jV, iZ := ⟨iZm⟩, noethU := hN, noethZ := ?_,
            isOpen := hop, isClosed := hiZ, qc := ?_, hij := ?_, finiteZ := hZfin,
            discreteZ := inferInstance,
            connU := hconn, smoothU := hsm, geomConnU := hgc, x := x, σ := σ, hσ := hσ,
            hirr := hirr, ident := ⟨φ, ψ', N, h₁, h₂⟩ }⟩
  · change IsNoetherian (Spec (.of (tRing p ⧸ I)))
    infer_instance
  · haveI : CompactSpace ((pvSite p).inclusion.obj V) := hN.toCompactSpace
    haveI : QuasiSeparatedSpace (Spec (.of (ZMod p))) := inferInstance
    exact quasiCompact_of_compactSpace _
  · change Set.range f.base = (Set.range iZm.base)ᶜ
    rw [hrange, hC]
    exact (compl_compl _).symm

/-- (I2–) Existence of the excision pieces for `B = H^•_c(T', R¹π_! 𝓛)`. -/
theorem exists_pvExcision (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) : Nonempty (PVExcision ℓ (pvB p ℓ ρ hρ)) := by
  obtain ⟨D⟩ := exists_pvOpenClosed (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ
  have h : ∀ i, ∃ (α : D.C i ⟶ pvB p ℓ ρ hρ i) (β : pvB p ℓ ρ hρ i ⟶ D.Zc i),
      Function.Exact α.hom β.hom := by
    intro i
    have key := Stacks.EtaleCohomology.LAdicSheaf.exists_exact_rationalGeometricCompactlySupportedCohomology_openClosed
      (B := pvSite p) (ℓ := ℓ) (X := pvT p) (f := tStructure p) (j := tComp p)
      (kbar := AlgebraicClosure (ZMod p))
    exact key (pvF p ℓ ρ hρ) i D.jU D.iZ D.hij (fun n => D.hfin hℓ i n)
  choose α β hαβ using h
  exact ⟨{ C := D.C, Z := D.Zc, ext := α, res := β, exact := hαβ, Z_pos := D.Z_pos hℓ,
           C_two := D.C_two hℓ }⟩
/-- **PV instance** assembled from the leaves above: `A = H^•_c(X', 𝓛)`. -/
theorem exists_pvInput_concrete (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (hℓ : ℓ ≠ p) :
    ∃ P : DirichletWeylBound.CharSum.PV.PVInput.{0, 1, 1, 1, 1} ℚ_[ℓ],
      (∀ i, Nonempty (cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] P.A i)) ∧
        DirichletWeylBound.CharSum.PV.PVVanishing P := by
  obtain ⟨E⟩ := exists_pvExcision (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ _ hχ hψ ι hdiv hpow hFrob hℓ
  refine ⟨{ A := fun i => pvA p ℓ ρ hρ i
            B := fun i => pvB p ℓ ρ hρ i
            C := fun i => E.C i
            Z := fun i => E.Z i
            leray := fun i => (pv_leray (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ i).some
            ext := fun i => (E.ext i).hom
            res := fun i => (E.res i).hom
            exact := fun i => E.exact i }, fun i => cohH_equiv_pvA i, ?_⟩
  exact ⟨pvB_neg, pvB_zero hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ, pvB_high hℓ, E.Z_pos, E.C_two⟩

end DirichletWeylBound.CharSum.Sheaf
