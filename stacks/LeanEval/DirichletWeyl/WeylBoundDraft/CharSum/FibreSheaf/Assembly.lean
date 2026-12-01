module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Lisse
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Rep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreSetup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreGeometric
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreCohomology
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepBasePoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.IsogenyStalk
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreDim
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibrePointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Frobenius
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.ProductRep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Assembly of the lisse rank-two sheaf `G = R¹π_! 𝓛_χ` (leaf `L1.A4`, BLUEPRINT-CS-L1.md §2)

(The setup `X'_full`, `famObj'`, `incMor`, the units `w, w-1, rw-1` is in `FibreSetup`.)  See there and
the original docstring: `hdiv : p - 1 ∣ ℓ - 1` is needed so that `μ_{p-1} ⊂ ℚ_ℓ`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale
  Stacks.Frobenius

namespace DirichletWeylBound.CharSum

section Leaves

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Leaf A4-K (Kummer sheaf on the total family).**  The rank-one Kummer representation of
`π₁(X'_full)` (for `p - 1 ∣ ℓ - 1`) whose geometric Frobenius at a closed point `z` is
`χ(Nm w(z)) χ̄(Nm (w-1)(z)) χ̄(Nm (rw-1)(z))`: the product representation of the Kummer characters of
the units `w, w - 1, r w - 1` (cf. `Sheaf.exists_kummerRep`, which does this for five units on the
arrangement surface). -/
theorem exists_kummerSheaf (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) :
    ∃ (x₀ : GeometricPoint (fullFam p))
      (τ : EtaleFundamentalGroup (fullFam p) x₀ →* GL (Fin 1) ℚ_[ℓ]) (_ : Continuous τ)
      (_ : ∀ γ, ((τ γ : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1),
      (∀ z : closedPoints (fullFam p),
        ι (((τ (geometricFrobeniusFamily (fullStr p) x₀ z) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
          χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal fullW)) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullW - 1))) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullR * fullW - 1)))) ∧
      ∀ (g : (ZMod p)[X]) [Fact (g ≠ 0)] (y : (lineObj' g).1),
        FibreGeometric ℓ (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y)
          (((fullSite p).inclusion.map (famMor g)).fiberι y)
          ((fullSite p).inclusion.map (incMor g)) x₀ τ := by
  classical
  let x₀ : GeometricPoint (fullFam p) := (fullFam p).algClosedPoint (Classical.arbitrary _)
  let cs : Fin 3 → MulChar (ZMod p) ℂ := ![χ, χ⁻¹, χ⁻¹]
  let u : Fin 3 → (fullRing p)ˣ := kummerUnits
  have hu0 : ((u 0 : (fullRing p)ˣ) : fullRing p) = fullW := rfl
  have hu1 : ((u 1 : (fullRing p)ˣ) : fullRing p) = fullW - 1 := coe_fullUnitW1
  have hu2 : ((u 2 : (fullRing p)ˣ) : fullRing p) = fullR * fullW - 1 := coe_fullUnitRW
  let φ : Fin 3 → (EtaleFundamentalGroup (fullFam p) x₀ →* (ZMod p)ˣ) := kummerPhi x₀
  let c : Fin 3 → ((ZMod p)ˣ →* ℚ_[ℓ]ˣ) := kummerCoeff ℓ ι hdiv χ
  refine ⟨x₀, productRep φ c, continuous_productRep φ c (fun i => Kummer.continuous_character _ _ _ _),
    ?_, ?_, fun g _ y => kummerSheaf_fibre_geometric_ne_one ℓ g ι hdiv χ hχ x₀ y⟩
  · intro γ
    have h := productRep_pow_eq_one φ c γ
    rw [ZMod.card] at h
    have h2 := congrArg (fun m : GL (Fin 1) ℚ_[ℓ] => (m : Matrix (Fin 1) (Fin 1) ℚ_[ℓ])) h
    simp only [Units.val_pow_eq_pow_val, Units.val_one, productRep_apply_val] at h2
    rw [← map_pow] at h2
    have h3 := congrFun (congrFun h2 0) 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h3
    rw [productRep_apply_val, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact h3
  intro z
  haveI := finite_residueField (fullStr p) z.1 z.2
  set t := (nonempty_finiteEtaleFiberFunctorIso _ (geometricPointAt _ z.1) x₀).some
  have hF : geometricFrobeniusFamily (fullStr p) x₀ z =
      (frobeniusDataOfPath x₀ z t).element⁻¹ := rfl
  have hi : ∀ i, ι ((c i (φ i (frobeniusDataOfPath x₀ z t).element⁻¹) : ℚ_[ℓ])) =
      cs i (Algebra.norm (ZMod p)
        (Ideal.Quotient.mk (PrimeSpectrum.asIdeal z.1) (u i : fullRing p))) := by
    intro i
    have hn : ((Kummer.normUnit (ZMod p) (u i) z.1 : (ZMod p)ˣ) : ZMod p) =
        Algebra.norm (ZMod p) (Ideal.Quotient.mk (PrimeSpectrum.asIdeal z.1) (u i : fullRing p)) := by
      rw [Kummer.coe_normUnit, ← Kummer.norm_quotient_eq_norm_residueRingHom]
    rw [Kummer.character_frobenius_inv]
    show ι (DirichletChar.adicLiftUnits ι hdiv (cs i)⁻¹ _ : ℚ_[ℓ]) = _
    rw [DirichletChar.ι_adicLiftUnits, ← hn]
    rw [MulChar.inv_apply', Units.val_inv_eq_inv_val, inv_inv]
  rw [hF, productRep_apply_val, Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_prod]
  rw [Fin.prod_univ_three]
  rw [hi 0, hi 1, hi 2, hu0, hu1, hu2]
  rfl

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (g : (ZMod p)[X]) [Fact (g ≠ 0)]

/-- The fibre of `X'_g → U_g` over a point is smooth of relative dimension one over `κ(y)`. -/
instance fibre_smoothOfRelativeDimension (y : PrimeSpectrum (lineRing p g)) :
    SmoothOfRelativeDimension 1
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y) := by
  let i := famFibreIso (g := g) y
  have hw := Arrow.w i.hom
  haveI : IsIso i.hom.left := inferInstanceAs (IsIso ((Arrow.leftFunc.mapIso i).hom))
  haveI : IsIso i.hom.right := inferInstanceAs (IsIso ((Arrow.rightFunc.mapIso i).hom))
  have h1 : (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y) =
      i.hom.left ≫ (Spec.map (CommRingCat.ofHom (algebraMap y.asIdeal.ResidueField (famRing
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))))) ≫ inv i.hom.right :=
    (IsIso.eq_comp_inv i.hom.right).2 hw.symm
  rw [h1]
  haveI := smoothOfRelativeDimension_famStructure
    (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g))
  exact (inferInstance : SmoothOfRelativeDimension (0 + (1 + 0))
    (i.hom.left ≫ (Spec.map (CommRingCat.ofHom (algebraMap y.asIdeal.ResidueField (famRing
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))))) ≫ inv i.hom.right))

section FibreSplit

theorem linearEquiv_coe_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] V)
    (k : ℕ) : ((e ^ k : V ≃ₗ[K] V) : V →ₗ[K] V) = (e : V →ₗ[K] V) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl

variable [Fact (ℓ ≠ p)] (ι : ℚ_[ℓ] →+* ℂ) (χ : MulChar (ZMod p) ℂ)
    (x₀ : GeometricPoint (fullFam p))
    (τ : EtaleFundamentalGroup (fullFam p) x₀ →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
    {N : ℕ} (x : LinePoint g N)
    (hB : (fullSite p).Contains (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1))
    [IsNoetherian (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1)]
    [LocallyOfFiniteType (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [QuasiCompact (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [IsSeparated (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [Fintype ((lineScheme p g).residueField (lineClosed x).1)] (kbar : Type) [Field kbar]
    [Algebra ((lineScheme p g).residueField (lineClosed x).1) kbar]
    [IsAlgClosure ((lineScheme p g).residueField (lineClosed x).1) kbar]
    [CharP ((lineScheme p g).residueField (lineClosed x).1) p]
    (hcard : Fintype.card ((lineScheme p g).residueField (lineClosed x).1) =
      p ^ residueDegree (lineHom p g) (linePt x))
    (jw : CompactificationOf (Over.mk
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)))

/-- The sheaf `𝓛|_{X'_y}` on the fibre of `X'_g → U_g` over the closed point `y = lineClosed x`. -/
abbrev fibreL : SmallEtale.LAdicSheaf (fullSite p)
    ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ :=
  LAdicSheaf.inverseImage
    (ObjectProperty.homMk (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) :
      (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB ⟶ famObj' g)
    (LAdicSheaf.inverseImage (incMor g)
      (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ))

/-- `H^i_c(X'_{y,k̄}, 𝓛|_{X'_y})`. -/
abbrev fibreH (i : ℤ) : ModuleCat ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p)
        ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar
        (fibreL ℓ g x₀ τ hτ x hB) i

/-- The Frobenius of `κ(y)` on `H^i_c(X'_{y,k̄}, 𝓛|_{X'_y})`. -/
abbrev fibreFrob (i : ℤ) : fibreH ℓ g x₀ τ hτ x hB kbar jw i ⟶ fibreH ℓ g x₀ τ hτ x hB kbar jw i :=
  LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
        (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p)
        ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
        (residueDegree (lineHom p g) (linePt x)) hcard (fibreL ℓ g x₀ τ hτ x hB) i

/-- The fibre `X'_y` is affine (it is `D(w(w-1)(bw-1)) ⊆ 𝔸¹_{κ(y)}`). -/
theorem fibre_isAffine : IsAffine (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) :=
  @IsAffine.of_isIso _ _ (Arrow.leftFunc.mapIso (famFibreIso (g := g) (lineClosed x).1)).hom
    (Iso.isIso_hom _) (show IsAffine (Spec (.of (famRing (algebraMap (lineRing p g) (lineClosed x).1.asIdeal.ResidueField (lineParam g))))) from inferInstance)

/-- The fibre `X'_y ⟶ Spec κ(y)` is smooth of relative dimension one. -/
theorem fibre_smooth : SmoothOfRelativeDimension 1
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) := by
  have h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap
      (lineClosed x).1.asIdeal.ResidueField (famRing (algebraMap (lineRing p g)
        (lineClosed x).1.asIdeal.ResidueField (lineParam g)))))) :=
    smoothOfRelativeDimension_famStructure
      (K := (lineClosed x).1.asIdeal.ResidueField)
      (algebraMap (lineRing p g) (lineClosed x).1.asIdeal.ResidueField (lineParam g))
  haveI := (smoothOfRelativeDimension_isStableUnderBaseChange 1).respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension 1)
    (famFibreIso (g := g) (lineClosed x).1)).2 h

/-- Transport of geometric connectedness along an isomorphism of arrows over `Spec` of fields. -/
theorem connectedSpace_pullback_of_arrow_iso {X X' : Scheme} {κs κ' kbar : Type} [Field κs]
    [Field κ'] [Field kbar] [Algebra κs kbar] (ψ : κ' →+* κs)
    (f : X ⟶ Spec (.of κs)) (f' : X' ⟶ Spec (.of κ')) (e : Arrow.mk f ≅ Arrow.mk f')
    (he : e.hom.right = Spec.map (CommRingCat.ofHom ψ))
    (hc : ∀ [Algebra κ' kbar], ConnectedSpace ↥(Limits.pullback f'
      (Spec.map (CommRingCat.ofHom (algebraMap κ' kbar))))) :
    ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap κs kbar)))) := by
  letI : Algebra κ' kbar := ((algebraMap κs kbar).comp ψ).toAlgebra
  have hcs := hc
  have hw : Spec.map (CommRingCat.ofHom (algebraMap κ' kbar)) =
      Spec.map (CommRingCat.ofHom (algebraMap κs kbar)) ≫ e.hom.right := by
    rw [he, ← Spec.map_comp]; rfl
  have h1 : f' ≫ e.inv.right = e.inv.left ≫ f := by
    have := e.inv.w
    simpa using this.symm
  have h2 : Spec.map (CommRingCat.ofHom (algebraMap κ' kbar)) ≫ e.inv.right =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap κs kbar)) := by
    rw [hw, Category.assoc, ← Arrow.comp_right, Iso.hom_inv_id]; exact Category.comp_id _
  let m := Limits.pullback.map _ _ _ _ e.inv.left (𝟙 _) e.inv.right h1 h2
  haveI : IsIso e.inv.left := Iso.isIso_hom (Arrow.leftFunc.mapIso e.symm)
  haveI : IsIso e.inv.right := Iso.isIso_hom (Arrow.rightFunc.mapIso e.symm)
  haveI : IsIso m := inferInstance
  exact m.homeomorph.connectedSpace_iff.mp hcs

/-- The fibre `X'_y` is geometrically connected. -/
theorem fibre_connected_pullback :
    ConnectedSpace ↥(Limits.pullback
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)
      (Spec.map (CommRingCat.ofHom (algebraMap ((lineScheme p g).residueField (lineClosed x).1) kbar)))) :=
  connectedSpace_pullback_of_arrow_iso
    (Scheme.Spec.residueFieldIso (.of (lineRing p g)) (lineClosed x).1).inv.hom _ _
    (famFibreIso (g := g) (lineClosed x).1) rfl
    (fun {_} => connectedSpace_pullback_famStructure _ _)

/-- **(A4-F-1)** `H⁰_c = H²_c = 0` for `𝓛|_{X'_y}`: the fibre is a smooth affine geometrically
connected curve, `𝓛|_{X'_y}` is isogenous to `ℱ_{τ ∘ φ_t ∘ h_*}`
(`inverseImage_inverseImage_representationSheaf_isogeny_of_basePointIso`), and `τ ∘ h_*` is non-trivial
on the geometric `π₁` by `hgeo` (`FibreGeometric`; for the Kummer sheaf this is
`kummerSheaf_fibre_geometric_ne_one`).  `H⁰_c` vanishes by `subsingleton_H0_of_isAffine`, `H²_c` by
`subsingleton_H2_of_geometric_nontrivial`. -/
theorem fibre_subsingleton_H0_H2
    (hcard : Fintype.card ((lineScheme p g).residueField (lineClosed x).1) =
      p ^ residueDegree (lineHom p g) (linePt x))
    (hgeo : FibreGeometric ℓ (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)
      (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1)
      ((fullSite p).inclusion.map (incMor g)) x₀ τ) :
    Subsingleton (fibreH ℓ g x₀ τ hτ x hB kbar jw 0) ∧
      Subsingleton (fibreH ℓ g x₀ τ hτ x hB kbar jw 2) := by
  classical
  haveI hYc := fibre_connected_nonempty g (lineClosed x).1
  haveI := fibre_isAffine g x
  haveI := fibre_smooth g x
  haveI : ConnectedSpace ↥(Limits.pullback
      (show (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) ⟶
        Spec (.of ((lineScheme p g).residueField (lineClosed x).1)) from
        ((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)
      (Spec.map (CommRingCat.ofHom (algebraMap ((lineScheme p g).residueField (lineClosed x).1) kbar)))) :=
    fibre_connected_pullback g x kbar
  set Y := (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB with hY
  set ι₁ : Y ⟶ famObj' g := ObjectProperty.homMk
    (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) with hι₁
  set v : GeometricPoint Y.1 := Y.1.algClosedPoint hYc.toNonempty.some with hv
  obtain ⟨ρ, hρ, t, hργ', hiso⟩ :=
    exists_inverseImage_inverseImage_representationSheaf_isogeny_basePoint
      (ℓ := ℓ) (B := fullSite p) (incMor g) ι₁ x₀ v τ hτ
  obtain ⟨γ, hγ1, hγ2⟩ := hgeo v t
  have hργ : ρ γ = τ (etaleFundamentalGroupBasePointHom t
      (etaleFundamentalGroupMap (incMor g).hom (v.map ι₁.hom) (etaleFundamentalGroupMap ι₁.hom v γ))) :=
    hργ' γ
  constructor
  · haveI := subsingleton_H0_of_isAffine (B := fullSite p)
      (k := (lineScheme p g).residueField (lineClosed x).1) Y ℓ
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar v ρ hρ
    exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
      (k := (lineScheme p g).residueField (lineClosed x).1) (X := Y)
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar hiso 0
  · haveI := subsingleton_H2_of_geometric_nontrivial (B := fullSite p)
      (k := (lineScheme p g).residueField (lineClosed x).1) Y ℓ
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
      (residueDegree (lineHom p g) (linePt x)) hcard (Fact.out) v ρ hρ γ hγ1 (hργ ▸ hγ2)
    exact subsingleton_rationalGeometricCompactlySupportedCohomology_of_isogenous ℓ
      (k := (lineScheme p g).residueField (lineClosed x).1) (X := Y)
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar hiso 2

/-- **(A4-F-2)** `H^i_c(X'_{y,k̄}, 𝓛|_{X'_y})` is finite dimensional over `ℚ_ℓ`
(`LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology`, Weil; the direct
application timed out in `isDefEq` on the `LAdicSheaf` instance arguments). -/
theorem fibre_finiteDimensional (hcard : Fintype.card ((lineScheme p g).residueField (lineClosed x).1) =
      p ^ residueDegree (lineHom p g) (linePt x)) (i : ℤ) :
    FiniteDimensional ℚ_[ℓ] (fibreH ℓ g x₀ τ hτ x hB kbar jw i) := by
  haveI : IsNoetherian (((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber
      (lineClosed x).1) hB).1) := ‹_›
  have h := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    (fullSite p) ℓ kbar p _ hcard (Fact.out)
    ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB)
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw
  exact h (fibreL ℓ g x₀ τ hτ x hB) i

/-- **(A4-F-3)** The Frobenius of `κ(y)` on `H^i_c` is invertible. -/
theorem fibre_isIso_frob (i : ℤ) : IsIso (fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i) := inferInstance

/-- The morphism `X'_y ⟶ X'_full` (`fiberι ≫ incMor`). -/
abbrev fibreToFull : (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) ⟶ fullFam p :=
  ((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1 ≫ (fullSite p).inclusion.map (incMor g)

/-- The residue degree `[κ(z) : κ(h z)]` of the map `h = fibreToFull` at `z`. -/
def fibreResidueMapDegree (z : (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1)) : ℕ :=
  letI := ((fibreToFull g x).residueFieldMap z).hom.toAlgebra
  Module.finrank ((fullFam p).residueField ((fibreToFull g x).base z))
    ((((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1).residueField z)

/-- The inclusion of the fibre over a closed point of a Jacobson scheme is locally of finite type. -/
theorem locallyOfFiniteType_fiberι {X U : Scheme} [JacobsonSpace U] (f : X ⟶ U) (u : U)
    (hu : IsClosed {u}) : LocallyOfFiniteType (f.fiberι u) := by
  haveI h0 : LocallyOfFiniteType (U.fromSpecResidueField u) :=
    isClosed_singleton_iff_locallyOfFiniteType.1 hu
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
    (IsPullback.of_hasPullback f (U.fromSpecResidueField u)).flip h0

/-- **(A4-F-4a)** closed points of `X'_y` map to closed points of `X'_full`
(`X'_y ⟶ X'_full` is of finite type between finite type `𝔽_p`-schemes). -/
theorem fibre_closedPoint_map
    (z : closedPoints (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1)) :
    (fibreToFull g x).base z.1 ∈ closedPoints (fullFam p) := by
  have hcomm : (incMor g).hom ≫ fullStr p = famHom g ≫ lineHom p g := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  haveI hJ : JacobsonSpace (lineScheme p g) := LocallyOfFiniteType.jacobsonSpace (lineHom p g)
  haveI hJ' : JacobsonSpace (fullFam p) := LocallyOfFiniteType.jacobsonSpace (fullStr p)
  haveI h1 : LocallyOfFiniteType (incMor g).hom := by
    have : LocallyOfFiniteType ((incMor g).hom ≫ fullStr p) := by
      rw [hcomm]; infer_instance
    exact locallyOfFiniteType_of_comp _ (fullStr p)
  haveI h2 : LocallyOfFiniteType (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) :=
    locallyOfFiniteType_fiberι (famHom g) _ (mem_closedPoints_iff.1 (lineClosed x).2)
  haveI h3 : LocallyOfFiniteType ((fullSite p).inclusion.map (incMor g)) := h1
  haveI : LocallyOfFiniteType (fibreToFull g x) := locallyOfFiniteType_comp _ _
  exact (fibreToFull g x).closePoints_subset_preimage_closedPoints z.2

/-- **(A4-F-4b) Cohomological trace formula on the fibre (closed-point form).**  For `M ≥ 1`, the
alternating trace of `(F_κ)^M` on `H^i_c(X'_{y,k̄}, 𝓛|_{X'_y})` equals the sum over the closed points
`z` of `X'_y` with `deg_κ z ∣ M` of `deg_κ z * (τ(Frob_{h z})^{[κ(z):κ(hz)]})^{M/deg_κ z}`.
Proof: `fibreL` is isogenous to `ℱ_ρ` (`exists_inverseImage_inverseImage_representationSheaf_isogeny`),
isogenous sheaves have conjugate cohomology Frobenius
(`rationalGeometricCompactlySupportedCohomologyIsogenyIso`); then `traceFormula_closed`-style
(`LAdicSheaf.finsum_trace_pow_eq_of_traceFormula`, `finsum_trace_pow_eq_sum_range_three`) for the
representation sheaf on the general scheme `X'_y`, with `ρ(Frob_z) = τ(Frob_{hz})^{[κ z:κ hz]}`
up to conjugacy (`exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow`). -/
theorem fibre_trace_eq_finsum (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (fibreH ℓ g x₀ τ hτ x hB kbar jw i)
            ((fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i).hom ^ M) =
      ∑ᶠ (z : closedPoints (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1))
        (_ : residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
            (lineClosed x).1) z.1 ∣ M),
        (residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
            (lineClosed x).1) z.1 : ℚ_[ℓ]) *
          (((τ (geometricFrobeniusFamily (fullStr p) x₀
              ⟨(fibreToFull g x).base z.1, fibre_closedPoint_map g x z⟩) : GL (Fin 1) ℚ_[ℓ]) :
              Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ fibreResidueMapDegree g x z.1) ^
            (M / residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
              (lineClosed x).1) z.1) := by
  classical
  have hℓ : ℓ ≠ p := Fact.out
  haveI := fibre_smoothOfRelativeDimension g (lineClosed x).1
  haveI hYc := fibre_connected_nonempty g (lineClosed x).1
  haveI : ConnectedSpace (famObj' g).1 :=
    connectedSpace_spec_famRing (R := lineRing p g) (lineParam g)
  haveI : IsNoetherian (famObj' g).1 := inferInstanceAs (IsNoetherian (famScheme g))
  set Y := (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB
    with hY
  set ι₁ : Y ⟶ famObj' g := ObjectProperty.homMk
    (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) with hι₁
  set v : GeometricPoint Y.1 := Y.1.algClosedPoint hYc.toNonempty.some with hv
  obtain ⟨ρ, hρ, t, hval, hiso⟩ :=
    Stacks.EtaleCohomology.exists_inverseImage_inverseImage_representationSheaf_isogeny_basePoint
      (ℓ := ℓ) (B := fullSite p) (incMor g) ι₁ x₀ v τ hτ
  have key := Stacks.EtaleCohomology.LAdicSheaf.finsum_trace_representationSheaf_eq
    (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p) Y ℓ
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
    (residueDegree (lineHom p g) (linePt x)) hcard hℓ v ρ hρ M hM
  have hR : ∀ i : ℤ, LinearMap.trace ℚ_[ℓ] _
        ((fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i).hom ^ M) =
      LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
          (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p) Y ℓ
          (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
          (residueDegree (lineHom p g) (linePt x)) hcard
          (LAdicSheaf.representationSheaf (fullSite p) Y v ρ hρ) i).hom ^ M) := fun i =>
    Stacks.EtaleCohomology.LAdicSheaf.trace_frobenius_pow_eq_of_isogenous
      (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p) Y ℓ
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
      (residueDegree (lineHom p g) (linePt x)) hcard hiso i M
  have hs : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hL : ∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (fibreH ℓ g x₀ τ hτ x hB kbar jw i)
            ((fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i).hom ^ M) =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _
          ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
            (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p) Y ℓ
            (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw
            kbar p (residueDegree (lineHom p g) (linePt x)) hcard
            (LAdicSheaf.representationSheaf (fullSite p) Y v ρ hρ) (i : ℤ)).hom ^ M) := by
    rw [hs]
    simp [Finset.sum_range_succ, hR]
    ring
  rw [hL, ← key]
  refine finsum_congr fun z => finsum_congr fun _ => ?_
  have hz := fibre_closedPoint_map g x z
  rw [Stacks.EtaleCohomology.matrix_trace_pow_fin_one]
  congr 2
  exact Stacks.EtaleCohomology.entry_representation_geometricFrobeniusFamily
    (ι₁.hom) ((incMor g).hom) _ _ x₀ v τ t ρ hval z hz

theorem nat_arith {m N n F : ℕ} (hm : 0 < m) (hd : m ∣ N) (h : m * F = N * n) :
    F = N / m * n ∧ N * n = m * (N / m * n) := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm]
  refine ⟨?_, by ring⟩
  have : m * F = m * (q * n) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left hm this

/-- **(A4-F-4c) Point sum for the fibre.**  The closed-point sum of `fibre_trace_eq_finsum`, with the
Frobenius values from `hK`, is the fibre sum over `𝔽_{p^{Nn}}`
(`Σ_w χ(w) χ̄(w-1) χ̄(xw-1)`) for suitable embeddings `φ n : 𝔽_{p^N} → 𝔽_{p^{Nn}}`, `φ 1 = id`.
Closed points `z` of `X'_y` with `deg_κ z ∣ M` correspond to `κ`-algebra maps `famRing → 𝔽_{p^{Nn}}`
(`X'_y = Spec famRing(b)`, `Fibre.lean`), as in `Curve.pointSum_eq_curveSum`; `hK` and
`Nm_{κ(z)/𝔽_p} = Nm_{κ(hz)/𝔽_p}^{[κ z:κ hz]}`. -/
theorem fibre_finsum_eq_fibreSumSeq
    (hK : ∀ z : closedPoints (fullFam p),
        ι (((τ (geometricFrobeniusFamily (fullStr p) x₀ z) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
          χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal fullW)) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullW - 1))) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullR * fullW - 1)))) (hN : 1 ≤ N) :
    ∃ φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n),
      (haveI : Fintype (GaloisField p N) := Fintype.ofFinite _;
        fibreSumSeq χ x.1 φ 1 = fibreSum (liftChar χ N) x.1) ∧
      ∀ n : ℕ, 1 ≤ n →
        ι (∑ᶠ (z : closedPoints (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1))
          (_ : residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
              (lineClosed x).1) z.1 ∣ N / residueDegree (lineHom p g) (linePt x) * n),
          (residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
              (lineClosed x).1) z.1 : ℚ_[ℓ]) *
            (((τ (geometricFrobeniusFamily (fullStr p) x₀
                ⟨(fibreToFull g x).base z.1, fibre_closedPoint_map g x z⟩) : GL (Fin 1) ℚ_[ℓ]) :
                Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ fibreResidueMapDegree g x z.1) ^
              (N / residueDegree (lineHom p g) (linePt x) * n /
                residueDegree (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField
                  (lineClosed x).1) z.1)) =
          fibreSumSeq χ x.1 φ n := by
  classical
  have hemb : ∀ n : ℕ, 1 ≤ n → Nonempty (GaloisField p N →+* GaloisField p (N * n)) := fun n hn => by
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := GaloisField p N)
      (L := GaloisField p (N * n))
      (by rw [GaloisField.finrank p (by omega), GaloisField.finrank p (by positivity)]
          exact dvd_mul_right _ _)
    exact ⟨f.toRingHom⟩
  refine ⟨fun n hn => (hemb n hn).some, ?_, fun n hn => ?_⟩
  · simp only [fibreSumSeq, dif_pos (le_refl 1)]
    exact fibreSum_ringHom χ hN (Nat.mul_one N) _ x.1
  · set y : lineScheme p g := (lineClosed x).1 with hy
    haveI : Finite (fibreKappa g y) := finite_fibreKappa x
    set σ : fibreKappa g y →+* GaloisField p (N * n) := (hemb n hn).some.comp (fibreSigma x) with hσ
    letI : Algebra (fibreKappa g y) (GaloisField p (N * n)) := σ.toAlgebra
    haveI : IsScalarTower (ZMod p) (fibreKappa g y) (GaloisField p (N * n)) :=
      IsScalarTower.of_algebraMap_eq fun r =>
        (congrFun (congrArg DFunLike.coe
          (RingHom.ext_zmod (σ.comp (algebraMap (ZMod p) (fibreKappa g y)))
            (algebraMap (ZMod p) (GaloisField p (N * n))))) r).symm
    have hm : Module.finrank (ZMod p) (fibreKappa g y) = residueDegree (lineHom p g) (linePt x) :=
      finrank_fibreKappa x
    have hmpos : 0 < Module.finrank (ZMod p) (fibreKappa g y) := Module.finrank_pos
    have hh := Module.finrank_mul_finrank (ZMod p) (fibreKappa g y) (GaloisField p (N * n))
    rw [GaloisField.finrank p (by positivity), hm] at hh
    obtain ⟨hM, hmM'⟩ := nat_arith (hm ▸ hmpos) (residueDegree_linePt_dvd hN x) hh
    have hmM : N * n = Module.finrank (ZMod p) (fibreKappa g y) *
        (N / residueDegree (lineHom p g) (linePt x) * n) := by rw [hm]; exact hmM'
    haveI : Finite (fibreRing g y →ₐ[fibreKappa g y] GaloisField p (N * n)) :=
      Finite.of_equiv _ (famPointsEquiv (L := GaloisField p (N * n)) (fibreB g y)).symm
    letI : Fintype (fibreRing g y →ₐ[fibreKappa g y] GaloisField p (N * n)) := Fintype.ofFinite _
    let cs : Fin 3 → MulChar (ZMod p) ℂ := ![χ, χ⁻¹, χ⁻¹]
    have main := fibre_finsum_eq_sum_algHom g y ι cs (M' := N * n) (Nat.mul_pos (by omega) (by omega)) hM hmM
      (fun P => ((τ (geometricFrobeniusFamily (fullStr p) x₀ P) : GL (Fin 1) ℚ_[ℓ]) :
          Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0)
      (fun P => by
        rw [hK P, Fin.prod_univ_three]
        simp [cs, fullU])
      (fibre_closedPoint_map g x)
    refine main.trans ?_
    rw [sum_algHom_eq_sum_w g y cs]
    have hb : algebraMap (fibreKappa g y) (GaloisField p (N * n)) (fibreB g y) =
        (hemb n hn).some x.1 := by
      show σ (fibreB g y) = _
      rw [hσ, RingHom.comp_apply]
      exact congrArg _ (fibreSigma_B x)
    rw [hb, congrFun (CurveEuler.fibreSumSeq_eq_curveSum χ x.1 (fun n hn => (hemb n hn).some)) n]
    simp only [CurveEuler.curveSum, dif_pos hn]
    congr

/-- **(A4-F-4) Trace formula for the fibre.**  For suitable embeddings `φ n : 𝔽_{p^N} → 𝔽_{p^{Nn}}`
(with `φ 1 = id` up to the cast), the alternating trace of `(F_κ)^{(N/m) n}` on `H^i_c(X'_{y,k̄}, 𝓛|_{X'_y})`
is the fibre sum `Σ_{w ∈ 𝔽_{p^{Nn}}} χ(w) χ̄(w-1) χ̄(xw-1)` over `𝔽_{p^{Nn}}`:
`fibre_trace_eq_finsum` (A4-F-4b) and `fibre_finsum_eq_fibreSumSeq` (A4-F-4c). -/
theorem fibre_traceFormula
    (hK : ∀ z : closedPoints (fullFam p),
        ι (((τ (geometricFrobeniusFamily (fullStr p) x₀ z) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
          χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal fullW)) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullW - 1))) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullR * fullW - 1)))) (hN : 1 ≤ N) :
    ∃ φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n),
      (haveI : Fintype (GaloisField p N) := Fintype.ofFinite _;
        fibreSumSeq χ x.1 φ 1 = fibreSum (liftChar χ N) x.1) ∧
      ∀ n : ℕ, 1 ≤ n →
        ι (∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (fibreH ℓ g x₀ τ hτ x hB kbar jw i)
            ((fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i).hom ^
              (N / residueDegree (lineHom p g) (linePt x) * n))) =
          fibreSumSeq χ x.1 φ n := by
  obtain ⟨φ, h1, h2⟩ := fibre_finsum_eq_fibreSumSeq (ℓ := ℓ) (g := g) (ι := ι) (χ := χ) (x₀ := x₀) (τ := τ) (x := x) hK hN
  refine ⟨φ, h1, fun n hn => ?_⟩
  rw [fibre_trace_eq_finsum ℓ g x₀ τ hτ x hB kbar hcard jw _
    (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) (residueDegree_linePt_dvd hN x)) ?_) hn)]
  · exact h2 n hn
  · exact Nat.pos_of_ne_zero (fun h => by
      have := residueDegree_linePt_dvd hN x
      rw [h] at this; omega)

end FibreSplit

/-- **Leaf A4-F (fibre cohomology).**  Let `𝓛` be the Kummer sheaf of `exists_kummerSheaf`.  For
a rational point `x ∈ U_g(𝔽_{p^N})` with closed point `y` (residue degree `m`), any compactification of
the fibre `X'_y = 𝔸¹ ∖ {0, 1, 1/r(x)}` over `κ(y)`, the `H¹_c` of the fibre with coefficients in
`𝓛|_{X'_y}` has dimension two, and the `(N/m)`-th power of the Frobenius of `κ(y)` (= the Frobenius of
`𝔽_{p^N}`) has trace `- I_{χ_N}(r(x))`.
Proof: A2' (`Fibre`: fibre = `D(w(w-1)(bw-1))`), rewrite the sheaf as `ℱ_{τ∘h_*}` and base change to `𝔽_{p^N}`
(`FrobeniusBaseChange`), A3a (`FibreCohomology`) for `H⁰_c = H²_c = 0`, the trace formula on the curve with the
Frobenius values of `hK`, and A3b (`FibreDim`) for `dim = 2` and the trace. -/
theorem fibre_finrank_trace (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (x₀ : GeometricPoint (fullFam p))
    (τ : EtaleFundamentalGroup (fullFam p) x₀ →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
    (hK : ∀ z : closedPoints (fullFam p),
        ι (((τ (geometricFrobeniusFamily (fullStr p) x₀ z) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
          χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal fullW)) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullW - 1))) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullR * fullW - 1))))
    {N : ℕ} (hN : 1 ≤ N) (x : LinePoint g N)
    (hgeo : FibreGeometric ℓ (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)
      (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1)
      ((fullSite p).inclusion.map (incMor g)) x₀ τ)
    (hB : (fullSite p).Contains (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1))
    [IsNoetherian (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1)]
    [LocallyOfFiniteType (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [QuasiCompact (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [IsSeparated (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1)]
    [Fintype ((lineScheme p g).residueField (lineClosed x).1)] (kbar : Type) [Field kbar]
    [Algebra ((lineScheme p g).residueField (lineClosed x).1) kbar]
    [IsAlgClosure ((lineScheme p g).residueField (lineClosed x).1) kbar]
    [CharP ((lineScheme p g).residueField (lineClosed x).1) p]
    (hcard : Fintype.card ((lineScheme p g).residueField (lineClosed x).1) =
      p ^ residueDegree (lineHom p g) (linePt x))
    (jw : CompactificationOf (Over.mk
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1))) :
    Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p)
        ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar
        (LAdicSheaf.inverseImage
          (ObjectProperty.homMk (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) :
            (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB ⟶ famObj' g)
          (LAdicSheaf.inverseImage (incMor g)
            (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ))) ((1 : ℕ) : ℤ)) = 2 ∧
    haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
    ι (LinearMap.trace ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p)
        ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar
        (LAdicSheaf.inverseImage
          (ObjectProperty.homMk (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) :
            (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB ⟶ famObj' g)
          (LAdicSheaf.inverseImage (incMor g)
            (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ))) ((1 : ℕ) : ℤ))
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
        (k := (lineScheme p g).residueField (lineClosed x).1) (fullSite p)
        ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB) ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField (lineClosed x).1) jw kbar p
        (residueDegree (lineHom p g) (linePt x)) hcard
        (LAdicSheaf.inverseImage
          (ObjectProperty.homMk (((fullSite p).inclusion.map (famMor g)).fiberι (lineClosed x).1) :
            (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber (lineClosed x).1) hB ⟶ famObj' g)
          (LAdicSheaf.inverseImage (incMor g)
            (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ))) ((1 : ℕ) : ℤ)).hom ^
          (N / residueDegree (lineHom p g) (linePt x)))) =
      - fibreSum (liftChar χ N) x.1 := by
  classical
  haveI hfd : ∀ i, FiniteDimensional ℚ_[ℓ] (fibreH ℓ g x₀ τ hτ x hB kbar jw i) :=
    fibre_finiteDimensional ℓ g x₀ τ hτ x hB kbar jw hcard
  obtain ⟨hH0, hH2⟩ := fibre_subsingleton_H0_H2 ℓ g x₀ τ hτ x hB kbar jw hcard hgeo
  obtain ⟨φ, hφ1, hφ⟩ := fibre_traceFormula ℓ g ι χ x₀ τ hτ x hB kbar hcard jw hK hN
  haveI hiso := fibre_isIso_frob ℓ g x₀ τ hτ x hB kbar hcard jw
  let e : ∀ i, fibreH ℓ g x₀ τ hτ x hB kbar jw i ≃ₗ[ℚ_[ℓ]] fibreH ℓ g x₀ τ hτ x hB kbar jw i :=
    fun i => (asIso (fibreFrob ℓ g x₀ τ hτ x hB kbar hcard jw i)).toLinearEquiv
  let D : FibreCohData.{1} ℚ_[ℓ] ι (fibreSumSeq χ x.1 φ) :=
    { V := fun i => fibreH ℓ g x₀ τ hτ x hB kbar jw i
      F := fun i => e i ^ (N / residueDegree (lineHom p g) (linePt x))
      zero := hH0
      two := hH2
      trace_formula := fun n hn => by
        rw [← hφ n hn]
        refine congrArg ι (Finset.sum_congr rfl fun i _ => ?_)
        refine congrArg _ (congrArg _ ?_)
        rw [linearEquiv_coe_pow, ← pow_mul]
        rfl }
  have h := FibreCohData.finrank_and_trace χ hN x.1 x.2.1 x.2.2.1 φ D
  refine ⟨h.1, ?_⟩
  have h1 := h.2 1 le_rfl
  rw [pow_one, hφ1] at h1
  have h2 := linearEquiv_coe_pow (e 1) (N / residueDegree (lineHom p g) (linePt x))
  refine Eq.trans (congrArg ι (congrArg (LinearMap.trace ℚ_[ℓ] _) ?_)) h1
  exact h2.symm

end Leaves

section Linear

open Module in
/-- Matrices and endomorphisms with the same characteristic polynomial have the same trace
(`n = finrank V ≠ 0`). -/
theorem matrix_trace_eq_trace_of_charpoly_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n : ℕ} [NeZero n] (hV : finrank K V = n) (A : Matrix (Fin n) (Fin n) K) (f : End K V)
    (h : A.charpoly = f.charpoly) : A.trace = LinearMap.trace K V f := by
  let b := Module.finBasisOfFinrankEq K V hV
  rw [LinearMap.trace_eq_matrix_trace K b f, Matrix.trace_eq_neg_charpoly_coeff A,
    Matrix.trace_eq_neg_charpoly_coeff, h, ← LinearMap.charpoly_toMatrix f b]

end Linear

section Glue

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (g : (ZMod p)[X]) [Fact (g ≠ 0)]

instance : LocallyOfFiniteType ((fullSite p).inclusion.map (famMor g)) :=
  inferInstanceAs (LocallyOfFiniteType (famHom g))
instance : QuasiCompact ((fullSite p).inclusion.map (famMor g)) :=
  inferInstanceAs (QuasiCompact (famHom g))
instance : IsSeparated ((fullSite p).inclusion.map (famMor g)) :=
  inferInstanceAs (IsSeparated (famHom g))
instance : IsOpenImmersion ((fullSite p).inclusion.map (lineMor g)) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (lineRing p g)))))
instance : IsNoetherian (lineScheme p g) := by infer_instance
instance : IsNoetherian (famScheme g) := by
  have : IsNoetherianRing (famRing (lineParam g)) :=
    Algebra.FiniteType.isNoetherianRing (lineRing p g) _
  infer_instance
instance : ConnectedSpace (lineScheme p g) := inferInstance

/-- A compactification of `π : X'_g ⟶ U_g` (Nagata). -/
def famComp : CompactificationOf (Over.mk ((fullSite p).inclusion.map (famMor g))) :=
  have hc : CompactSpace (lineScheme p g) := inferInstanceAs (CompactSpace (Spec (.of (lineRing p g))))
  have hq : QuasiSeparatedSpace (lineScheme p g) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (lineRing p g))))
  have : IsCofiltered (CompactificationOf (Over.mk ((fullSite p).inclusion.map (famMor g)))) :=
    @isCofiltered_compactificationOf _ _ ((fullSite p).inclusion.map (famMor g)) hc hq
      inferInstance inferInstance inferInstance
  Classical.choice IsCofiltered.nonempty

/-- A nonzero polynomial `g` has a point `r ∈ 𝔽_{p^N}` with `r ≠ 0, 1`, `g(r) ≠ 0`, for `N` large. -/
theorem exists_linePoint : ∃ N : ℕ, 1 ≤ N ∧ Nonempty (LinePoint g N) := by
  classical
  have hg : g ≠ 0 := Fact.out
  set d := (lineDisc p g).natDegree with hd
  refine ⟨d + 1, by omega, ?_⟩
  haveI : Fintype (GaloisField p (d + 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p (d + 1)) = p ^ (d + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (d + 1) (by omega)
  have hlt : d < p ^ (d + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  set P := (lineDisc p g).map (algebraMap (ZMod p) (GaloisField p (d + 1))) with hP
  have hP0 : P ≠ 0 := by
    rw [hP]; exact (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) _).injective).2
      (lineDisc_ne_zero hg)
  have hPd : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_map]
  by_contra hno
  apply hP0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Finset.univ (fun r _ => ?_)
    (by rw [hPd, Finset.card_univ, hcard]; exact hlt)
  by_contra hr
  apply hno
  refine ⟨⟨r, ?_, ?_, ?_⟩⟩
  all_goals
    intro h
    apply hr
    simp [hP, lineDisc, Polynomial.eval_map, h]

/-- **Leaf `L1.A4` (lisse locus, rank two).**  There are a nonzero `g` and a continuous representation of
`π₁(U_g)` of rank `2` with the traces of `- I_χ`, for `χ` nonprincipal and `p - 1 ∣ ℓ - 1`; it is the
representation attached to the lisse sheaf `R¹π_! 𝓛_χ` (generic lisseness of `Rπ_!` (A1),
`H⁰_c = H²_c = 0` of the fibres, trace formula on the fibres (A3), stalk formula (A2)). -/
theorem exists_traceRep (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ∃ (g : (ZMod p)[X]) (_ : Fact (g ≠ 0)) (ρ : EtaleFundamentalGroup (lineScheme p g) (lineBase g) →*
        Matrix.GeneralLinearGroup (Fin 2) ℚ_[ℓ]), Continuous ρ ∧ HasFibreTraces ℓ ι χ g ρ := by
  classical
  obtain ⟨x₀, τ, hτ, -, hK, hG⟩ := exists_kummerSheaf ℓ ι hdiv χ hχ
  have hL := LAdicSheaf.representationSheaf_isLisse (fullSite p) (fullObj p) x₀ τ hτ
  obtain ⟨g₀, hg₀, ⟨g, rfl⟩, hlisse⟩ :=
    exists_ne_zero_forall_isLisse_higherDirectImageShriek (fullSite p) ℓ (R := (ZMod p)[X])
      (affObj p).property (fullMor p) _ hL (Polynomial.X * (Polynomial.X - 1))
      (mul_ne_zero Polynomial.X_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)))
  have hg : g ≠ 0 := right_ne_zero_of_mul hg₀
  haveI : Fact (g ≠ 0) := ⟨hg⟩
  have hlisse' := hlisse (lineObj' g) (famObj' g) (lineMor g) (incMor g) (famMor g) (famComp g)
    inferInstance
    (by
      have := PrimeSpectrum.localization_away_comap_range (lineRing p g) (lineDisc p g)
      exact this.le)
    (isPullback_famStructure (R := (ZMod p)[X]) (K := lineRing p g) Polynomial.X) 1
  obtain ⟨n, ρ, hρ, hcp⟩ := exists_rep_charpoly_fibre (B := fullSite p) (ℓ := ℓ) (U := famObj' g)
    (W := lineObj' g) (lineBase g) (famMor g) (famComp g) (k := ZMod p) (lineHom p g)
    (LAdicSheaf.inverseImage (incMor g)
      (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ)) 1 hlisse'
  have key : ∀ {N : ℕ}, 1 ≤ N → ∀ x : LinePoint g N, n = 2 ∧
      haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
      ι (Matrix.trace (ρ (lineFrob x) : Matrix (Fin n) (Fin n) ℚ_[ℓ])) =
        - fibreSum (liftChar χ N) x.1 := by
    intro N hN x
    classical
    set y := lineClosed x with hy
    have hyc : IsClosedImmersion ((lineScheme p g).fromSpecResidueField y.1) :=
      isClosed_singleton_iff_isClosedImmersion.mp y.2
    have h1 : (fullSite p).Contains (Spec (.of ((lineScheme p g).residueField y.1))) :=
      Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
        ((lineScheme p g).fromSpecResidueField y.1) (lineObj' g).property
    have hB : (fullSite p).Contains (((fullSite p).inclusion.map (famMor g)).fiber y.1) :=
      Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) h1
    haveI : Finite ((lineScheme p g).residueField y.1) := finite_residueField (lineHom p g) y.1 y.2
    letI : Fintype ((lineScheme p g).residueField y.1) := Fintype.ofFinite _
    haveI : CharP ((lineScheme p g).residueField y.1) p :=
      charP_of_injective_ringHom (fieldToResidue (lineHom p g) y.1).hom.injective p
    have hcard : Fintype.card ((lineScheme p g).residueField y.1) =
        p ^ residueDegree (lineHom p g) y.1 := by
      letI : Algebra (ZMod p) ((lineScheme p g).residueField y.1) :=
        (fieldToResidue (lineHom p g) y.1).hom.toAlgebra
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := (lineScheme p g).residueField y.1)
      rw [ZMod.card] at this
      convert this using 2
      rfl
    haveI : IsNoetherian (((fullSite p).inclusion.map (famMor g)).fiber y.1) := by
      have := LocallyOfFiniteType.isLocallyNoetherian
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)
      have : CompactSpace (((fullSite p).inclusion.map (famMor g)).fiber y.1) :=
        ⟨by
          simpa using (quasiCompact_iff
            (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)).mp inferInstance
            Set.univ isOpen_univ isCompact_univ⟩
      exact ⟨⟩
    haveI : IsSeparated (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) :=
      inferInstanceAs (IsSeparated (Limits.pullback.snd ((fullSite p).inclusion.map (famMor g))
        ((lineScheme p g).fromSpecResidueField y.1)))
    let jw : CompactificationOf (Over.mk
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)) :=
      Classical.choice IsCofiltered.nonempty
    have hl := fibre_finrank_trace ℓ g ι χ hχ x₀ τ hτ hK hN x (hG g (lineClosed x).1) hB
      (AlgebraicClosure ((lineScheme p g).residueField y.1)) hcard jw
    haveI := Module.finite_of_finrank_pos (R := ℚ_[ℓ]) (by rw [hl.1]; norm_num)
    have hc := hcp y hB (AlgebraicClosure ((lineScheme p g).residueField y.1)) p _ hcard jw
    have hc2 := charpoly_map_pow_eq ρ (geometricFrobeniusFamily (lineHom p g) (lineBase g) y) _ hc
      (N / residueDegree (lineHom p g) (linePt x))
    have hfrob : lineFrob x = geometricFrobeniusFamily (lineHom p g) (lineBase g) y ^
        (N / residueDegree (lineHom p g) (linePt x)) := rfl
    rw [← hfrob] at hc2
    have hn : n = 2 := by
      have := congrArg Polynomial.natDegree hc2
      rwa [Matrix.charpoly_natDegree_eq_dim, LinearMap.charpoly_natDegree, hl.1,
        Fintype.card_fin] at this
    subst hn
    refine ⟨rfl, ?_⟩
    have := matrix_trace_eq_trace_of_charpoly_eq (K := ℚ_[ℓ]) (n := 2) hl.1 _ _ hc2
    rw [Matrix.trace] at this ⊢
    rw [this]
    exact hl.2
  obtain ⟨N₀, hN₀, ⟨x₁⟩⟩ := exists_linePoint g
  obtain rfl : n = 2 := (key hN₀ x₁).1
  exact ⟨g, inferInstance, ρ, hρ, fun N hN x => (key hN x).2⟩

end Glue

end DirichletWeylBound.CharSum
