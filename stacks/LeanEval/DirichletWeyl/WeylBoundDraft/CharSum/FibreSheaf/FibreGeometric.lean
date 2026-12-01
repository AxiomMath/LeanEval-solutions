module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreSetup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepBasePoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Naturality
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMap
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.BaseChangeEquivalence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Geometric non-triviality of the Kummer sheaf on a fibre

For the restriction of a rank-one representation `τ` of `π₁(X'_full)` to a fibre `X'_y`, the
vanishing
of `H⁰_c` and `H²_c` needs `τ ∘ h_*` to be non-trivial on the *geometric* `π₁` of the fibre
(`FibreCohomology.subsingleton_H0_H2_of_pullback`).  `FibreGeometric` is this condition, in the form
produced by `exists_inverseImage_inverseImage_representationSheaf_isogeny`: for every geometric
point
`v` of the fibre `Y` and every change of base point `t` of fibre functors, some `γ ∈ π₁(Y, v)`
dying in `π₁(S)` has `τ (φ_t (f_* (ι_* γ))) ≠ 1`.

`kummerSheaf_fibre_geometric_ne_one` (sorried, own task) says that the Kummer representation of
`exists_kummerSheaf` has this property for every fibre when `χ ≠ 1`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale
  Stacks.Frobenius

namespace DirichletWeylBound.CharSum

universe u

/-- **Geometric non-triviality.**  `τ : π₁(W, x₀) → GL₁(ℚ_ℓ)` is non-trivial on the geometric
fundamental group of `Y` (kernel of `π₁(Y) → π₁(S)`), pulled back along `Y ⟶ Z ⟶ W`, for every
geometric point `v` of `Y` and every change of base point `t`. -/
def FibreGeometric (ℓ : ℕ) [Fact ℓ.Prime] {W Z Y S : Scheme.{u}} [ConnectedSpace W]
    [ConnectedSpace Z] [ConnectedSpace Y]
    [ConnectedSpace S] [IsNoetherian W]
    (s : Y ⟶ S) (h₁ : Y ⟶ Z) (h₂ : Z ⟶ W) (x₀ : GeometricPoint W)
    (τ : EtaleFundamentalGroup W x₀ →* GL (Fin 1) ℚ_[ℓ]) : Prop :=
  ∀ (v : GeometricPoint Y)
    (t : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor ((v.map h₁).map h₂)),
    ∃ γ : EtaleFundamentalGroup Y v, etaleFundamentalGroupMap s v γ = 1 ∧
      τ (etaleFundamentalGroupBasePointHom t
        (etaleFundamentalGroupMap h₂ (v.map h₁) (etaleFundamentalGroupMap h₁ v γ))) ≠ 1

section Transport

variable {W : Scheme.{u}} [ConnectedSpace W]

/-- Bookkeeping for base points: if `z`, `z'` are both transports of elements `κ₁ ∈ π₁(m₁)`,
`κ₂ ∈ π₁(m₂)` along the (propositional) identifications of the base points, then change of base
point commutes with the identification. -/
theorem exists_basePointHom_eq {x₀ : GeometricPoint W} {m₁ m₂ u u' : GeometricPoint W}
    (hm : m₂ = m₁) (h1 : m₁ = u) (h2 : m₂ = u')
    (κ₁ : EtaleFundamentalGroup W m₁) (κ₂ : EtaleFundamentalGroup W m₂)
    (hκ : etaleFundamentalGroupMulEquiv (eqToIso (congrArg finiteEtaleFiberFunctor hm)) κ₂ = κ₁)
    (z : EtaleFundamentalGroup W u) (z' : EtaleFundamentalGroup W u')
    (hz : etaleFundamentalGroupMulEquiv (eqToIso (congrArg finiteEtaleFiberFunctor h1)) κ₁ = z)
    (hz' : etaleFundamentalGroupMulEquiv (eqToIso (congrArg finiteEtaleFiberFunctor h2)) κ₂ = z')
    (t : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor u) :
    ∃ t' : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor u',
      etaleFundamentalGroupBasePointHom t z = etaleFundamentalGroupBasePointHom t' z' := by
  subst hm h1 h2
  refine ⟨t, ?_⟩
  simp only [eqToIso_refl, etaleFundamentalGroupMulEquiv_refl] at hκ hz hz'
  rw [← hz, ← hz', ← hκ]

theorem etaleFundamentalGroupMulEquiv_map_congr {Y : Scheme.{u}} [ConnectedSpace Y]
    {k k' : Y ⟶ W} (e : k = k') (v : GeometricPoint Y) (σ : EtaleFundamentalGroup Y v) :
    etaleFundamentalGroupMulEquiv
        (eqToIso (congrArg (fun k : Y ⟶ W => finiteEtaleFiberFunctor (v.map k)) e))
        (etaleFundamentalGroupMap k v σ) = etaleFundamentalGroupMap k' v σ := by
  subst e
  simp only [eqToIso_refl, etaleFundamentalGroupMulEquiv_refl]

/-- **Transport of geometric non-triviality along an isomorphism of arrows.**  If
`(s : Y ⟶ S) ≅ (c : Y' ⟶ S')` and `Y ⟶ Z ⟶ W` factors as `Y ≅ Y' ⟶ W`, then it suffices to check
the condition of `FibreGeometric` for `c` and `h'`. -/
theorem fibreGeometric_of_arrowIso (ℓ : ℕ) [Fact ℓ.Prime] {Z Y S Y' S' : Scheme.{u}}
    [ConnectedSpace Z] [ConnectedSpace Y] [ConnectedSpace S] [ConnectedSpace Y']
    [ConnectedSpace S'] [IsNoetherian W]
    (s : Y ⟶ S) (h₁ : Y ⟶ Z) (h₂ : Z ⟶ W) (c : Y' ⟶ S') (h' : Y' ⟶ W) (α : Y ≅ Y') (β : S ≅ S')
    (hs : α.hom ≫ c = s ≫ β.hom) (hh : α.hom ≫ h' = h₁ ≫ h₂)
    (x₀ : GeometricPoint W) (τ : EtaleFundamentalGroup W x₀ →* GL (Fin 1) ℚ_[ℓ])
    (H : ∀ x : GeometricPoint Y', ∃ g' : EtaleFundamentalGroup Y' x,
      etaleFundamentalGroupMap c x g' = 1 ∧
      ∀ t' : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor (x.map h'),
        τ (etaleFundamentalGroupBasePointHom t' (etaleFundamentalGroupMap h' x g')) ≠ 1) :
    FibreGeometric ℓ s h₁ h₂ x₀ τ := by
  intro v t
  obtain ⟨g', hg'1, hg'⟩ := H (v.map α.hom)
  have := isEquivalence_finiteEtaleBaseChange_of_isIso α.hom
  have := isEquivalence_finiteEtaleBaseChange_of_isIso β.hom
  obtain ⟨γ, hγ⟩ := (bijective_etaleFundamentalGroupMap_of_isEquivalence α.hom v).2 g'
  refine ⟨γ, ?_, ?_⟩
  · -- `s_* γ = 1`
    have B1 := etaleFundamentalGroupMulEquiv_mapCompIso α.hom c v γ
    rw [hγ, hg'1] at B1
    have hκc : etaleFundamentalGroupMap (α.hom ≫ c) v γ = 1 :=
      (MulEquiv.map_eq_one_iff _).1 B1
    have hκs : etaleFundamentalGroupMap (s ≫ β.hom) v γ = 1 := by
      rw [← etaleFundamentalGroupMulEquiv_map_congr hs v γ, hκc, map_one]
    have A := etaleFundamentalGroupMulEquiv_mapCompIso s β.hom v γ
    rw [hκs, map_one] at A
    refine ((bijective_etaleFundamentalGroupMap_of_isEquivalence β.hom (v.map s)).1 ?_)
    rw [← A, map_one]
  · -- non-triviality
    obtain ⟨t', ht'⟩ := exists_basePointHom_eq (x₀ := x₀)
      (m₁ := v.map (h₁ ≫ h₂)) (m₂ := v.map (α.hom ≫ h'))
      (u := (v.map h₁).map h₂) (u' := (v.map α.hom).map h')
      (congrArg (fun k : Y ⟶ W => v.map k) hh)
      (GeometricPoint.map_map h₁ h₂ v).symm (GeometricPoint.map_map α.hom h' v).symm
      (etaleFundamentalGroupMap (h₁ ≫ h₂) v γ) (etaleFundamentalGroupMap (α.hom ≫ h') v γ)
      (etaleFundamentalGroupMulEquiv_map_congr hh v γ)
      (etaleFundamentalGroupMap h₂ (v.map h₁) (etaleFundamentalGroupMap h₁ v γ))
      (etaleFundamentalGroupMap h' (v.map α.hom) g')
      (etaleFundamentalGroupMulEquiv_mapCompIso h₁ h₂ v γ)
      (by rw [← hγ]; exact etaleFundamentalGroupMulEquiv_mapCompIso α.hom h' v γ) t
    rw [ht']
    exact hg' t'

end Transport

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The three units `w, w - 1, r w - 1` of `X'_full`. -/
abbrev kummerUnits : Fin 3 → (fullRing p)ˣ := ![fullUnitW, fullUnitW1, fullUnitRW]

/-- The three Kummer characters `π₁(X'_full, x₀) → (ℤ/p)ˣ` of the units `w, w - 1, r w - 1`. -/
abbrev kummerPhi (x₀ : GeometricPoint (fullFam p)) :
    Fin 3 → (EtaleFundamentalGroup (fullFam p) x₀ →* (ZMod p)ˣ) := fun i =>
  Kummer.character (ZMod p) (kummerUnits i) x₀
    (Kummer.nonempty_fiber (ZMod p) (kummerUnits i) x₀).some

/-- The coefficient characters `(ℤ/p)ˣ → ℚ_ℓˣ` (lifts of `χ, χ⁻¹, χ⁻¹`). -/
abbrev kummerCoeff (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (χ : MulChar (ZMod p) ℂ) :
    Fin 3 → ((ZMod p)ˣ →* ℚ_[ℓ]ˣ) := fun i =>
  DirichletChar.adicLiftUnits ι hdiv (![χ, χ⁻¹, χ⁻¹] i)⁻¹

variable (g : (ZMod p)[X]) [Fact (g ≠ 0)]

omit [Fact p.Prime] in
theorem productRep_eq_one_iff {Γ : Type*} [Group Γ] {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (φ : ι → (Γ →* kˣ)) (χ : ι → (kˣ →* ℚ_[ℓ]ˣ)) (σ : Γ) :
    productRep φ χ σ = 1 ↔ productChar φ χ σ = 1 := by
  unfold productRep
  rw [MonoidHom.comp_apply]
  exact (Units.map_injective (f := (Matrix.scalar (Fin 1) :
    ℚ_[ℓ] →+* Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).toMonoidHom) (by
      intro a b h
      simpa using congrArg (fun m : Matrix (Fin 1) (Fin 1) ℚ_[ℓ] => m 0 0) h)).eq_iff'
    (map_one _)

theorem adicLiftUnits_inv (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (χ : MulChar (ZMod p) ℂ)
    (u : (ZMod p)ˣ) :
    DirichletChar.adicLiftUnits ι hdiv χ⁻¹ u = (DirichletChar.adicLiftUnits ι hdiv χ u)⁻¹ := by
  apply Units.ext
  apply ι.injective
  rw [Units.val_inv_eq_inv_val, map_inv₀, DirichletChar.ι_adicLiftUnits,
    DirichletChar.ι_adicLiftUnits]
  exact MulChar.inv_apply_eq_inv' χ _

theorem adicLiftUnits_ne_one (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1) (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) : DirichletChar.adicLiftUnits ι hdiv χ ≠ 1 := by
  intro h
  apply hχ
  refine MulChar.ext fun u => ?_
  rw [← DirichletChar.ι_adicLiftUnits ι hdiv χ u, h]
  simp

/-- Change of base point does not affect the Kummer character. -/
theorem Kummer.character_etaleFundamentalGroupMulEquiv {k : Type} [Field k] [Fintype k]
    {A : Type} [CommRing A] [Algebra k A] [ConnectedSpace (Spec (.of A))] (f : Aˣ)
    {s x : GeometricPoint (Spec (.of A))}
    (t : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor x)
    (p₀ : (finiteEtaleFiberFunctor s).obj (Kummer.cover k f))
    (q₀ : (finiteEtaleFiberFunctor x).obj (Kummer.cover k f))
    (σ : EtaleFundamentalGroup (Spec (.of A)) s) :
    Kummer.character k f x q₀ (etaleFundamentalGroupMulEquiv t σ) = Kummer.character k f s p₀
        σ := by
  simp only [Kummer.character, MonoidHom.comp_apply]
  exact congrArg _ ((Kummer.torsorCover k f).character_etaleFundamentalGroupMulEquiv t p₀ q₀ σ)

/-- **Kummer product character on a fibre.**  Let `ψ₀ : fullRing p → famRing b` send `w ↦ w`,
`r ↦ b` (`b ≠ 0, 1`).  Then there is an element `g'` of the geometric fundamental group of the
curve `Spec famRing b` such that the product Kummer representation of `X'_full` is non-trivial on
its image, whatever the change of base point. -/
theorem exists_geometric_productRep_ne_one (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (x₀ : GeometricPoint (fullFam p))
    {κ : Type} [Field κ] (b : κ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (ψ₀ : fullRing p →+* famRing b)
    (hW : ψ₀ fullW = algebraMap κ[X] (famRing b) Polynomial.X)
    (hR : ψ₀ fullR = algebraMap κ (famRing b) b)
    (x : GeometricPoint (Spec (.of (famRing b)))) :
    ∃ g' : EtaleFundamentalGroup (Spec (.of (famRing b))) x,
      etaleFundamentalGroupMap (famStructure κ b) x g' = 1 ∧
      ∀ t' : finiteEtaleFiberFunctor x₀ ≅
          finiteEtaleFiberFunctor (x.map (Spec.map (CommRingCat.ofHom ψ₀))),
        productRep (kummerPhi x₀) (kummerCoeff ℓ ι hdiv χ)
          (etaleFundamentalGroupBasePointHom t'
            (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom ψ₀)) x g')) ≠ 1 := by
  classical
  let : Algebra (ZMod p) (famRing b) := (ψ₀.comp (algebraMap (ZMod p) (fullRing p))).toAlgebra
  have : ConnectedSpace (Spec (.of (famRing b))) := connectedSpace_spec_famRing b
  let ψ : fullRing p →ₐ[ZMod p] famRing b := { ψ₀ with commutes' := fun r => rfl }
  have hψ : ψ.toRingHom = ψ₀ := rfl
  set χ' : (ZMod p)ˣ →* ℚ_[ℓ]ˣ := DirichletChar.adicLiftUnits ι hdiv χ⁻¹ with hχ'
  have hχ'1 : χ' ≠ 1 := adicLiftUnits_ne_one ℓ ι hdiv _ (inv_ne_one.2 hχ)
  obtain ⟨g', hg'1, hne⟩ := exists_geometric_kummer_ne_one b x hb0 hb1 χ' hχ'1
    (fun i => (Kummer.nonempty_fiber (ZMod p) (fibreUnit b i) x).some)
  refine ⟨g', hg'1, fun t' h => hne ?_⟩
  have hU : ∀ i, Kummer.mapUnit (ZMod p) (kummerUnits i) ψ = fibreUnit b i := by
    intro i
    apply Units.ext
    fin_cases i
    · change ψ₀ ((fullUnitW (p := p) : (fullRing p)ˣ) : fullRing p) = _
      rw [coe_fullUnitW, hW]; rfl
    · change ψ₀ ((fullUnitW1 (p := p) : (fullRing p)ˣ) : fullRing p) =
        ((fibreUnit b 1 : (famRing b)ˣ) : famRing b)
      rw [coe_fullUnitW1, map_sub, map_one, hW, fibreUnit_coe_one, map_sub, map_one]
    · change ψ₀ ((fullUnitRW (p := p) : (fullRing p)ˣ) : fullRing p) =
        ((fibreUnit b 2 : (famRing b)ˣ) : famRing b)
      rw [coe_fullUnitRW, map_sub, map_one, map_mul, hW, hR, fibreUnit_coe_two, map_sub,
        map_one, map_mul, algebraMap_C_famRing]
  have hφ : ∀ i, kummerPhi x₀ i (etaleFundamentalGroupBasePointHom t'
      (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom ψ₀)) x g')) =
      Kummer.character (ZMod p) (fibreUnit b i) x
        (Kummer.nonempty_fiber (ZMod p) (fibreUnit b i) x).some g' := by
    intro i
    have e1 := Kummer.character_etaleFundamentalGroupMulEquiv (k := ZMod p) (kummerUnits i) t'
      (Kummer.nonempty_fiber (ZMod p) (kummerUnits i) x₀).some
      (Kummer.nonempty_fiber (ZMod p) (kummerUnits i) _).some
      (etaleFundamentalGroupBasePointHom t'
        (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom ψ₀)) x g'))
    rw [etaleFundamentalGroupMulEquiv_basePointHom] at e1
    have e2 := Kummer.character_map (ZMod p) (kummerUnits i) ψ x
      (Kummer.nonempty_fiber (ZMod p) (Kummer.mapUnit (ZMod p) (kummerUnits i) ψ) x).some
      (Kummer.nonempty_fiber (ZMod p) (kummerUnits i) _).some g'
    rw [hψ] at e2
    refine e1.symm.trans (e2.symm.trans ?_)
    exact DFunLike.congr_fun (Kummer.character_congr (ZMod p) (hU i) x _ _) g'
  have h2 := (productRep_eq_one_iff ℓ _ _ _).1 h
  rw [productChar_apply, Fin.prod_univ_three] at h2
  have k1 : ∀ u, kummerCoeff ℓ ι hdiv χ 1 u = (χ' u)⁻¹ := fun u => by
    change DirichletChar.adicLiftUnits ι hdiv (χ⁻¹)⁻¹ u = _
    rw [inv_inv, hχ', adicLiftUnits_inv ℓ ι hdiv χ, inv_inv]
  have k2 : ∀ u, kummerCoeff ℓ ι hdiv χ 2 u = (χ' u)⁻¹ := fun u => by
    change DirichletChar.adicLiftUnits ι hdiv (χ⁻¹)⁻¹ u = _
    rw [inv_inv, hχ', adicLiftUnits_inv ℓ ι hdiv χ, inv_inv]
  have k0 : ∀ u, kummerCoeff ℓ ι hdiv χ 0 u = χ' u := fun u => rfl
  rw [k0, k1, k2, hφ 0, hφ 1, hφ 2] at h2
  exact h2

/-- **The Kummer sheaf is geometrically non-trivial on every fibre** (for `χ ≠ 1`).  The restriction
of
`productRep (kummerPhi x₀) (kummerCoeff ι hdiv χ)` to the fibre `X'_y` of `X'_g → U_g` is the Kummer
representation `fibreRep b _` of `FibreGlue` (functoriality of `Kummer.character` under pullback of
the unit), and `FibreGlue.exists_kernel_productChar_ne_one` provides the geometric element. -/
theorem kummerSheaf_fibre_geometric_ne_one (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (x₀ : GeometricPoint (fullFam p))
    (y : (lineObj' g).1) :
    FibreGeometric ℓ (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y)
      (((fullSite p).inclusion.map (famMor g)).fiberι y)
      ((fullSite p).inclusion.map (incMor g)) x₀
      (productRep (kummerPhi x₀) (kummerCoeff ℓ ι hdiv χ)) := by
  classical
  -- the residue field `κ'` of `y`, and the image `b` of `r`
  have hu : IsUnit (algebraMap (ZMod p)[X] (lineRing p g) (lineDisc p g)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu' : IsUnit (algebraMap (ZMod p)[X] (lineRing p g) Polynomial.X) ∧
      IsUnit (algebraMap (ZMod p)[X] (lineRing p g) (Polynomial.X - 1)) := by
    simp only [lineDisc, map_mul, IsUnit.mul_iff] at hu
    exact hu.1
  have hb0 : algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g) ≠ 0 :=
    (hu'.1.map (algebraMap (lineRing p g) y.asIdeal.ResidueField)).ne_zero
  have hb1 : algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g) ≠ 1 := by
    intro h
    refine (hu'.2.map (algebraMap (lineRing p g) y.asIdeal.ResidueField)).ne_zero ?_
    simp only [map_sub, map_one]
    exact sub_eq_zero.2 h
  -- the ring map `ψ₀ : O(X'_full) → O(Spec famRing b)`
  let ψ₀ : fullRing p →+* famRing (algebraMap (lineRing p g) y.asIdeal.ResidueField
      (lineParam g)) :=
    (famMap (algebraMap (lineRing p g) y.asIdeal.ResidueField) (lineParam g)).comp
      (famMap (algebraMap (ZMod p)[X] (lineRing p g)) (Polynomial.X : (ZMod p)[X]))
  have eB : ∀ y' : (ZMod p)[X][X],
      famMap (algebraMap (ZMod p)[X] (lineRing p g)) (Polynomial.X : (ZMod p)[X])
        (algebraMap (ZMod p)[X][X] (fullRing p) y') =
      algebraMap (lineRing p g)[X] (famRing (lineParam g))
        (Polynomial.mapRingHom (algebraMap (ZMod p)[X] (lineRing p g)) y') :=
    fun y' => famMap_algebraMap (K := lineRing p g) Polynomial.X y'
  have eA : ∀ y' : (lineRing p g)[X],
      famMap (algebraMap (lineRing p g) y.asIdeal.ResidueField) (lineParam g)
        (algebraMap (lineRing p g)[X] (famRing (lineParam g)) y') =
      algebraMap y.asIdeal.ResidueField[X] (famRing
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))
        (Polynomial.mapRingHom (algebraMap (lineRing p g) y.asIdeal.ResidueField) y') :=
    fun y' => famMap_algebraMap (K := y.asIdeal.ResidueField) (lineParam g) y'
  have hψ : ∀ z, ψ₀ z = famMap (algebraMap (lineRing p g) y.asIdeal.ResidueField) (lineParam g)
      (famMap (algebraMap (ZMod p)[X] (lineRing p g)) (Polynomial.X : (ZMod p)[X]) z) :=
    fun z => rfl
  have hW : ψ₀ fullW = algebraMap y.asIdeal.ResidueField[X] _ Polynomial.X := by
    rw [fullW, hψ, eB, eA]
    simp
  have hR : ψ₀ fullR = algebraMap y.asIdeal.ResidueField _
      (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)) := by
    rw [fullR, hψ, eB, eA]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]
    exact algebraMap_C_famRing _ _
  -- the two pullback squares
  have sq1 : IsPullback (((fullSite p).inclusion.map (famMor g)).fiberι y)
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y)
      ((fullSite p).inclusion.map (famMor g)) (Scheme.fromSpecResidueField _ y) :=
    IsPullback.of_hasPullback _ _
  let β := asIso (Spec.map (Scheme.Spec.residueFieldIso (.of (lineRing p g)) y).inv)
  have sq1' : IsPullback (((fullSite p).inclusion.map (famMor g)).fiberι y)
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y ≫ β.hom)
      (famHom g) (Spec.map (CommRingCat.ofHom (algebraMap (lineRing p g)
          y.asIdeal.ResidueField))) :=
    sq1.of_iso (Iso.refl _) (Iso.refl _) β (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa [β] using (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
        (.of (lineRing p g)) y).symm)
  have sq2 := isPullback_famStructure (R := lineRing p g) (K := y.asIdeal.ResidueField)
      (lineParam g)
  let α := sq1'.isoIsPullback _ _ sq2
  have hα1 := sq1'.isoIsPullback_hom_fst _ _ sq2
  have hα2 := sq1'.isoIsPullback_hom_snd _ _ sq2
  have hh : α.hom ≫ Spec.map (CommRingCat.ofHom ψ₀) =
      ((fullSite p).inclusion.map (famMor g)).fiberι y ≫ (fullSite p).inclusion.map (incMor g) := by
    have : Spec.map (CommRingCat.ofHom ψ₀) =
        Spec.map (CommRingCat.ofHom (famMap (algebraMap (lineRing p g) y.asIdeal.ResidueField)
          (lineParam g))) ≫ Spec.map (CommRingCat.ofHom
            (famMap (algebraMap (ZMod p)[X] (lineRing p g)) (Polynomial.X : (ZMod p)[X]))) := by
      rw [← Spec.map_comp]; rfl
    rw [this, ← Category.assoc, hα1]
    rfl
  have hH : ∀ x : GeometricPoint (Spec (.of (famRing
      (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g))))),
      ∃ g' : EtaleFundamentalGroup _ x,
      etaleFundamentalGroupMap (famStructure y.asIdeal.ResidueField
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g))) x g' = 1 ∧
      ∀ t' : finiteEtaleFiberFunctor x₀ ≅
          finiteEtaleFiberFunctor (x.map (Spec.map (CommRingCat.ofHom ψ₀))),
        productRep (kummerPhi x₀) (kummerCoeff ℓ ι hdiv χ)
          (etaleFundamentalGroupBasePointHom t'
            (etaleFundamentalGroupMap (Spec.map (CommRingCat.ofHom ψ₀)) x g')) ≠ 1 :=
    fun x => exists_geometric_productRep_ne_one ℓ ι hdiv χ hχ x₀ _ hb0 hb1 ψ₀ hW hR x
  exact fibreGeometric_of_arrowIso ℓ
    (s := ((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y)
    (h₁ := ((fullSite p).inclusion.map (famMor g)).fiberι y)
    (h₂ := (fullSite p).inclusion.map (incMor g))
    (c := famStructure y.asIdeal.ResidueField
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))
    (h' := Spec.map (CommRingCat.ofHom ψ₀)) α β hα2 hh x₀
    (productRep (kummerPhi x₀) (kummerCoeff ℓ ι hdiv χ)) hH

end DirichletWeylBound.CharSum
