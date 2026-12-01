module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge.Sign
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticSplit
public import LeanEval.Chowla.ChowlaDraft.Etale.SplitCoverSections
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticIntegralCharacter
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCoverMul
public import LeanEval.Chowla.ChowlaDraft.Etale.LissePermutationUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTwistModelFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.TorsorPermutationVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafScalarSplitting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Monoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsAlongIsomorphism
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.RingedBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.ConstructibleDescent
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormulaProper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseEtaleSheafTensorStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheafBasePoint

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Kummer bridge: square classes, tensor products and base change of `L_G`

## Main results

* `ChowlaDraft.KummerBridge.nonempty_kummerSheaf_iso_of_sq`: `L_G ≅ L_{G u²}`.
* `ChowlaDraft.KummerBridge.nonempty_kummerSheaf_mul_iso`: `L_G ⊗ L_{G'}` is `L_{G G'}`, via the
  sign modules.
* `ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso`: unit cokernels commute with
  finite base change.
* `ChowlaDraft.KummerBridge.nonempty_inverseImage_kummerSheaf_iso`: `L_G` is compatible with pullback.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.GroupCohomology

universe u

namespace ChowlaDraft.KummerBridge

open QuadraticCover

variable (B : BigEtaleSite.{u}) {A : Type u} [CommRing A] [ConnectedSpace (Spec (.of A))]
  (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
  (x : GeometricPoint (Spec (.of A))) (ℓ : ℕ) [Fact ℓ.Prime]

variable (G : A)

variable [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B (Spec (.of A)) hX)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian (Spec (.of A))]

variable {G} (h2 : IsUnit (2 : A)) (hG : IsUnit G)

section SquareClass

/-- The unit of `e^{-1} ⊣ e_*` for sheaves of modules is an isomorphism when `e` is an
isomorphism of schemes (the direct image is an equivalence). -/
theorem isIso_unit_etaleModuleInverseImageAdj_of_isIso {Λ : Type} [CommRing Λ] {X Y : Scheme.{u}}
    (e : Y ⟶ X) [IsIso e] (K : EtaleModules.{u, 0} Λ X) :
    IsIso ((etaleModuleInverseImageAdj.{u, 0} Λ e).unit.app K) := by
  have := isDenseSubsite_smallEtaleBaseChange_of_isIso e
  have : Limits.HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, 0}
  have : (etaleModuleDirectImage.{u, 0} Λ e).IsEquivalence :=
    inferInstanceAs ((Stacks.EtaleCohomology.smallEtaleBaseChange e).sheafPushforwardContinuous
      (ModuleCat.{u + 1} Λ) X.smallEtaleTopology Y.smallEtaleTopology).IsEquivalence
  have : IsIso (etaleModuleInverseImageAdj.{u, 0} Λ e).unit :=
    inferInstance
  infer_instance

/-- If `f' = f ≫ g` with `g` an isomorphism, then `coker f ≅ coker f'`. -/
noncomputable def cokernelIsoOfEqComp {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {X Y Y' : C} (f : X ⟶ Y) (g : Y ⟶ Y') [IsIso g] (f' : X ⟶ Y') (h : f' = f ≫ g)
    [Limits.HasCokernel f] [Limits.HasCokernel f'] : Limits.cokernel f ≅ Limits.cokernel f' :=
  have : Limits.HasCokernel (f ≫ g) := by subst h; infer_instance
  (Limits.cokernelCompIsIso f g).symm ≪≫ Limits.cokernelIsoOfEq h.symm

variable (N : ℕ)

/-- If `π' = e ≫ π` with `e` an isomorphism, the cokernels of the adjunction units
`Λ ⟶ π_* π⁻¹ Λ` and `Λ ⟶ π'_* π'⁻¹ Λ` are isomorphic. -/
noncomputable def cokernelUnitIsoOfIsIso {X Y Y' : Scheme.{u}} (π : Y ⟶ X) (e : Y' ⟶ Y)
    [IsIso e] (π' : Y' ⟶ X) (h : π' = e ≫ π) (K : EtaleModules.{u, 0} (ZMod N) X) :
    Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) π).unit.app K) ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) π').unit.app K) := by
  subst h
  have hu := isIso_unit_etaleModuleInverseImageAdj_of_isIso (Λ := (ZMod N)) e
    ((etaleModuleInverseImage.{u, 0} (ZMod N) π).obj K)
  have key := unit_etaleModuleInverseImageCompIso.{u, 0} (Λ := (ZMod N)) e π K
  -- unit' = unit ≫ iso
  let g : (etaleModuleDirectImage.{u, 0} (ZMod N) π).obj ((etaleModuleInverseImage.{u, 0} (ZMod N) π).obj K) ⟶
      (etaleModuleDirectImage.{u, 0} (ZMod N) (e ≫ π)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) (e ≫ π)).obj K) :=
    ((etaleModuleDirectImage.{u, 0} (ZMod N) π).map
          ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) e).unit.app
            ((etaleModuleInverseImage.{u, 0} (ZMod N) π).obj K)) ≫
        (etaleModuleDirectImageCompIso.{u, 0} (ZMod N) e π).hom.app _) ≫
      (etaleModuleDirectImage.{u, 0} (ZMod N) (e ≫ π)).map
        ((etaleModuleInverseImageCompIso.{u, 0} (ZMod N) e π).inv.app K)
  have : IsIso g := by
    have := (etaleModuleDirectImage.{u, 0} (ZMod N) π).map_isIso
      ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) e).unit.app
            ((etaleModuleInverseImage.{u, 0} (ZMod N) π).obj K))
    dsimp only [g]
    infer_instance
  have hun : (etaleModuleInverseImageAdj.{u, 0} (ZMod N) (e ≫ π)).unit.app K =
      (etaleModuleInverseImageAdj.{u, 0} (ZMod N) π).unit.app K ≫ g := by
    simp only [g, ← Category.assoc, ← key]
    simp [← Functor.map_comp]
  exact cokernelIsoOfEqComp _ g _ hun

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
lemma sqRoot_eval (u : Aˣ) (G' : A) (hGG' : G' = G * (u : A) ^ 2) :
    (poly G).eval₂ (algebraMap A (Ring G')) (algebraMap A (Ring G') ↑u⁻¹ * AdjoinRoot.root (poly G'))
      = 0 := by
  subst hGG'
  have h := root_sq (G * (u : A) ^ 2)
  have k : ((↑u⁻¹ : A)) ^ 2 * (G * (u : A) ^ 2) = G := by
    calc _ = G * ((↑u⁻¹ : A) * u) ^ 2 := by ring
      _ = G := by simp
  rw [show poly G = Polynomial.X ^ 2 - Polynomial.C G from rfl, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, mul_pow, h, ← map_pow, ← map_mul, k, sub_self]

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
/-- The `A`-algebra map `A[Y]/(Y² - G) → A[Y]/(Y² - G u²)`, `Y ↦ u⁻¹ Y`. -/
def sqAlgHom (u : Aˣ) (G' : A) (hGG' : G' = G * (u : A) ^ 2) : Ring G →ₐ[A] Ring G' :=
  AdjoinRoot.liftAlgHom (poly G) (Algebra.ofId A (Ring G'))
    (algebraMap A (Ring G') ↑u⁻¹ * AdjoinRoot.root (poly G')) (sqRoot_eval u G' hGG')

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
lemma sqAlgHom_root (u : Aˣ) (G' : A) (hGG' : G' = G * (u : A) ^ 2) :
    sqAlgHom u G' hGG' (AdjoinRoot.root (poly G)) =
      algebraMap A (Ring G') ↑u⁻¹ * AdjoinRoot.root (poly G') := by
  simp [sqAlgHom, AdjoinRoot.liftAlgHom_root]

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
/-- The `A`-algebra isomorphism `A[Y]/(Y² - G) ≃ A[Y]/(Y² - G u²)`, `Y ↦ u⁻¹ Y`. -/
def sqAlgEquiv (u : Aˣ) (G' : A) (hGG' : G' = G * (u : A) ^ 2) : Ring G ≃ₐ[A] Ring G' :=
  have hG : G = G' * ((↑u⁻¹ : Aˣ) : A) ^ 2 := by
    rw [hGG']
    calc G = G * ((u : A) * ↑u⁻¹) ^ 2 := by rw [Units.mul_inv]; simp
      _ = _ := by ring
  AlgEquiv.ofAlgHom (sqAlgHom u G' hGG') (sqAlgHom u⁻¹ G hG)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, sqAlgHom_root, map_mul, sqAlgHom_root]
      rw [AlgHom.commutes, AlgHom.id_apply, ← mul_assoc, ← map_mul]; simp))
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, sqAlgHom_root, map_mul, sqAlgHom_root]
      rw [AlgHom.commutes, AlgHom.id_apply, ← mul_assoc, ← map_mul]; simp))

end SquareClass

/-- **Square classes.** `L_G ≅ L_{G'}` if `G' = G u²` for a unit `u`. -/
theorem nonempty_kummerSheaf_iso_of_sq {G' : A} (u : Aˣ) (hGG' : G' = G * (u : A) ^ 2) :
    Nonempty (kummerSheaf B hX x ℓ G ≅ kummerSheaf B hX x ℓ G') := by
  let φ := sqAlgEquiv (G := G) u G' hGG'
  let e : Spec (.of (Ring G')) ⟶ Spec (.of (Ring G)) :=
    Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom)
  have : IsIso e := inferInstanceAs
    (IsIso (Spec.map (RingEquiv.toCommRingCatIso φ.toRingEquiv).hom))
  have h : π G' = e ≫ π G := by
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (φ.commutes a).symm
  exact ⟨cokernelUnitIsoOfIsIso (ℓ ^ (0 + 1)) (π G) e (π G') h (trivialSheaf B hX x ℓ)⟩

section SignTensor

open MonoidalCategory
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

/-- The action on the sign module is multiplication by the sign. -/
theorem signModule_ρ_down (hG : IsUnit G)
    (g : EtaleFundamentalGroup (Spec (.of A)) x) (v : ULift.{u + 1} (Fin 1 → ZMod (ℓ ^ (0 + 1)))) :
    (((signModule x ℓ h2 hG).obj.obj.obj.ρ g).asHom.hom v).down =
      (((quadraticSign h2 hG x g : ℤˣ) : ℤ) : ZMod (ℓ ^ (0 + 1))) • v.down := by
  ext i
  change (Matrix.mulVec ((quadraticIntegralCharacter h2 hG x ℓ g).val.map (PadicInt.toZModPow (0 + 1)))
    v.down) i = _
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [quadraticIntegralCharacter, Matrix.mulVec, dotProduct, Matrix.scalar_apply]
  rw [← Matrix.diagonal_intCast']
  simp

/-- **`ℱ_{χ_G} ⊗ ℱ_{χ_G'} ≅ ℱ_{χ_{GG'}}`** for the sign modules (mod `ℓ`): the multiplication
`(a, b) ↦ ab` is equivariant (`χ_{GG'} = χ_G χ_G'`), onto, and `Λ ⊗ Λ ≅ Λ`. -/
def lisseEtaleSheafSignTensorIso {G' : A} (hG : IsUnit G) (hG' : IsUnit G') :
    haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj (signModule x ℓ h2 hG) ⊗
        (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj (signModule x ℓ h2 hG') ≅
      (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj
        (signModule x ℓ h2 (hG.mul hG')) := by
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let Λ := ZMod (ℓ ^ (0 + 1))
  let μ : (signModule x ℓ h2 hG).obj.obj.obj.V →ₗ[Λ] (signModule x ℓ h2 hG').obj.obj.obj.V →ₗ[Λ]
      (signModule x ℓ h2 (hG.mul hG')).obj.obj.obj.V :=
    LinearMap.mk₂ Λ (fun (a : ULift.{u + 1} (Fin 1 → Λ)) (b : ULift.{u + 1} (Fin 1 → Λ)) =>
        ULift.up (a.down * b.down))
      (fun a₁ a₂ b => ULift.ext (add_mul a₁.down a₂.down b.down))
      (fun c a b => ULift.ext (smul_mul_assoc c a.down b.down))
      (fun a b₁ b₂ => ULift.ext (mul_add a.down b₁.down b₂.down))
      (fun c a b => ULift.ext (mul_smul_comm c a.down b.down))
  have hμ : ∀ (g : EtaleFundamentalGroup (Spec (.of A)) x)
      (a : (signModule x ℓ h2 hG).obj.obj.obj.V) (b : (signModule x ℓ h2 hG').obj.obj.obj.V),
      μ (((signModule x ℓ h2 hG).obj.obj.obj.ρ g).asHom.hom a)
        (((signModule x ℓ h2 hG').obj.obj.obj.ρ g).asHom.hom b) =
        (((signModule x ℓ h2 (hG.mul hG')).obj.obj.obj.ρ g).asHom.hom (μ a b)) := fun g a b => by
    refine ULift.ext ?_
    change (((signModule x ℓ h2 hG).obj.obj.obj.ρ g).asHom.hom a).down *
      (((signModule x ℓ h2 hG').obj.obj.obj.ρ g).asHom.hom b).down =
      (((signModule x ℓ h2 (hG.mul hG')).obj.obj.obj.ρ g).asHom.hom (μ a b)).down
    refine (congrArg₂ (· * ·) (signModule_ρ_down x ℓ h2 hG g a)
      (signModule_ρ_down x ℓ h2 hG' g b)).trans (Eq.trans ?_
      (signModule_ρ_down x ℓ h2 (hG.mul hG') g (μ a b)).symm)
    rw [quadraticSign_mul h2 hG hG' x g]
    change _ = _ • (a.down * b.down)
    simp only [MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
    rw [smul_mul_smul_comm]
  have hsurj : ∀ r : (signModule x ℓ h2 (hG.mul hG')).obj.obj.obj.V, ∃ p q, μ p q = r :=
    fun r => ⟨r, ULift.up 1, ULift.ext (mul_one r.down)⟩
  let e : ULift.{u + 1} (Fin 1 → Λ) ≃ₗ[Λ] Λ :=
    (ULift.moduleEquiv (R := Λ)).trans (LinearEquiv.funUnique (Fin 1) Λ Λ)
  have hcard : Nat.card (TensorProduct Λ (signModule x ℓ h2 hG).obj.obj.obj.V
      (signModule x ℓ h2 hG').obj.obj.obj.V) ≤
      Nat.card (signModule x ℓ h2 (hG.mul hG')).obj.obj.obj.V :=
    (Nat.card_congr ((TensorProduct.congr e e).trans (TensorProduct.rid Λ Λ)).toEquiv).le.trans
      (Nat.card_congr e.toEquiv).symm.le
  exact @asIso _ _ _ _ (lisseEtaleSheafTensorHom B ⟨Spec (.of A), hX⟩ x Λ μ hμ)
    (isIso_lisseEtaleSheafTensorHom B ⟨Spec (.of A), hX⟩ x Λ μ hμ hsurj hcard)

/-- **Multiplicativity.** `L_{G G'} ≅ L_G ⊗ L_{G'}`. -/
theorem nonempty_kummerSheaf_mul_iso (G' : A) (h2 : IsUnit (2 : A)) (hG : IsUnit G)
    (hG' : IsUnit G') :
    Nonempty (kummerSheaf B hX x ℓ (G * G') ≅
      ((etaleModuleTensor.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec (.of A))).obj
        (kummerSheaf B hX x ℓ G)).obj (kummerSheaf B hX x ℓ G')) := by
  obtain ⟨e₁⟩ := nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule B hX x ℓ h2 hG
  obtain ⟨e₂⟩ := nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule B hX x ℓ h2 hG'
  obtain ⟨e₃⟩ := nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule B hX x ℓ h2 (hG.mul hG')
  letI := Stacks.EtaleCohomology.etaleModuleMonoidalCategory.{u, 0}
    (ZMod (ℓ ^ (0 + 1))) (Spec (.of A))
  exact ⟨e₃ ≪≫ (lisseEtaleSheafSignTensorIso B hX x ℓ h2 hG hG').symm ≪≫
    tensorIso e₁.symm e₂.symm⟩

end SignTensor

/-- **Unit cokernels commute with finite base change.** For a pullback square with `f` finite,
`g⁻¹ coker (M ⟶ f_* f⁻¹ M) ≅ coker (g⁻¹ M ⟶ f'_* f'⁻¹ g⁻¹ M)`: `g⁻¹` is exact and the finite
base change map `g⁻¹ f_* ⟶ f'_* g'⁻¹` is invertible and compatible with the units. -/
theorem nonempty_inverseImage_cokernel_unit_iso (Λ : Type) [CommRing Λ]
    {X Y X' Y' : Scheme.{u}} (f : Y ⟶ X) (g : X' ⟶ X) (g' : Y' ⟶ Y) (f' : Y' ⟶ X')
    (sq : IsPullback g' f' f g) [IsFinite f] (M : EtaleModules.{u, 0} Λ X) :
    Nonempty ((etaleModuleInverseImage.{u, 0} Λ g).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} Λ f).unit.app M)) ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} Λ f').unit.app
        ((etaleModuleInverseImage.{u, 0} Λ g).obj M))) := by
  classical
  let G := etaleModuleInverseImage.{u, 0} Λ g
  have hmate := etaleModuleBaseChange_eq_mateEquiv.{u, 0} Λ f g g' f' (g' ≫ f) rfl sq.w
  let iso1 := etaleModuleInverseImageCompIso'.{u, 0} Λ f' g (g' ≫ f) sq.w
  let iso2 := etaleModuleInverseImageCompIso'.{u, 0} Λ g' f (g' ≫ f) rfl
  let e : (etaleModuleInverseImage.{u, 0} Λ f').obj (G.obj M) ≅
      (etaleModuleInverseImage.{u, 0} Λ g').obj ((etaleModuleInverseImage.{u, 0} Λ f).obj M) :=
    iso1.symm.app M ≪≫ iso2.app M
  have hunit := unit_mateEquiv (etaleModuleInverseImageAdj.{u, 0} Λ f)
    (etaleModuleInverseImageAdj.{u, 0} Λ f')
    (TwoSquare.mk _ _ _ _ (iso1.symm.hom ≫ iso2.symm.inv)) M
  have hunit' : G.map ((etaleModuleInverseImageAdj.{u, 0} Λ f).unit.app M) ≫
      (etaleModuleBaseChangeGeneral.{u, 0} Λ f g g' f' sq.w).app
        ((etaleModuleInverseImage.{u, 0} Λ f).obj M) =
      (etaleModuleInverseImageAdj.{u, 0} Λ f').unit.app (G.obj M) ≫
        (etaleModuleDirectImage.{u, 0} Λ f').map e.hom := by
    rw [hmate]; exact hunit
  let β : G.obj ((etaleModuleDirectImage.{u, 0} Λ f).obj
      ((etaleModuleInverseImage.{u, 0} Λ f).obj M)) ≅
      (etaleModuleDirectImage.{u, 0} Λ f').obj
        ((etaleModuleInverseImage.{u, 0} Λ f').obj (G.obj M)) :=
    haveI := isIso_etaleModuleBaseChange_app_of_isFinite.{u, 0} Λ f g g' f' sq
      ((etaleModuleInverseImage.{u, 0} Λ f).obj M)
    asIso ((etaleModuleBaseChangeGeneral.{u, 0} Λ f g g' f' sq.w).app _) ≪≫
      (etaleModuleDirectImage.{u, 0} Λ f').mapIso e.symm
  refine ⟨(asIso (Limits.cokernelComparison
      ((etaleModuleInverseImageAdj.{u, 0} Λ f).unit.app M) G)).symm ≪≫
    Limits.cokernel.mapIso _ _ (Iso.refl _) β ?_⟩
  simp only [Iso.refl_hom, Category.id_comp]
  show G.map _ ≫ ((etaleModuleBaseChangeGeneral.{u, 0} Λ f g g' f' sq.w).app _ ≫
    (etaleModuleDirectImage.{u, 0} Λ f').map e.symm.hom) = _
  rw [reassoc_of% hunit', ← Functor.map_comp, Iso.symm_hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- **Pullback of the trivial sheaf.** `g⁻¹` of the trivial lisse sheaf is the trivial lisse sheaf
(independent of the geometric points). -/
theorem nonempty_inverseImage_trivialSheaf_iso {A' : Type u} [CommRing A']
    [ConnectedSpace (Spec (.of A'))] (hX' : schemeSizeBelow B.cutoff (Spec (.of A')))
    (x' : GeometricPoint (Spec (.of A'))) (φ : A →+* A') :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1)))
        (Spec.map (CommRingCat.ofHom φ))).obj (trivialSheaf B hX x ℓ) ≅
      trivialSheaf B hX' x' ℓ) := by
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let f : (⟨Spec (.of A'), hX'⟩ : B.Scheme) ⟶ ⟨Spec (.of A), hX⟩ :=
    ObjectProperty.homMk (Spec.map (CommRingCat.ofHom φ))
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace (Spec (.of A)) x
    (x'.map f.hom)
  obtain ⟨e₀⟩ := nonempty_lisseEtaleSheaf_basePoint_iso B ⟨Spec (.of A), hX⟩
    (ZMod (ℓ ^ (0 + 1))) t (trivialContinuousModule (ℓ ^ (0 + 1)))
  obtain ⟨e₁⟩ := nonempty_etaleModuleInverseImage_lisseEtaleSheaf_iso B f x'
    (ZMod (ℓ ^ (0 + 1))) ((finiteTypeContinuousModuleRes.{0, u + 1, u + 1}
      (ZMod (ℓ ^ (0 + 1))) (etaleFundamentalGroupBasePointHom t)).obj
        (trivialContinuousModule (ℓ ^ (0 + 1))))
  refine ⟨(etaleModuleInverseImage.{u, 0} _ _).mapIso e₀ ≪≫ e₁ ≪≫
    (lisseEtaleSheaf B ⟨Spec (.of A'), hX'⟩ x' (ZMod (ℓ ^ (0 + 1)))).mapIso
    (finiteTypeContinuousModuleIsoOfLinearEquiv _ (LinearEquiv.refl _ _) fun σ v => rfl)⟩

section BaseChange

open Polynomial TensorProduct

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (p : R[X])

lemma aeval_root_map_algebraMap :
    aeval (AdjoinRoot.root (p.map (algebraMap R R'))) p = 0 := by
  have := AdjoinRoot.eval₂_root (p.map (algebraMap R R'))
  rw [eval₂_map] at this
  rw [aeval_def, IsScalarTower.algebraMap_eq R R' (AdjoinRoot (p.map (algebraMap R R'))),
    ← eval₂_map]
  exact AdjoinRoot.eval₂_root _

lemma eval₂_includeLeft_one_tmul_root :
    eval₂ ((Algebra.TensorProduct.includeLeft : R' →ₐ[R'] R' ⊗[R] AdjoinRoot p) : R' →+* R' ⊗[R] AdjoinRoot p)
      (1 ⊗ₜ AdjoinRoot.root p) (p.map (algebraMap R R')) = 0 := by
  have h0 : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h1 := congrArg (Algebra.TensorProduct.includeRight : AdjoinRoot p →ₐ[R] R' ⊗[R] _) h0
  rw [← aeval_algHom_apply, map_zero] at h1
  rw [eval₂_map]
  have e : ((Algebra.TensorProduct.includeLeft : R' →ₐ[R'] R' ⊗[R] AdjoinRoot p) : R' →+* R' ⊗[R] AdjoinRoot p).comp
      (algebraMap R R') = algebraMap R (R' ⊗[R] AdjoinRoot p) := by
    ext r
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [e]
  exact h1

/-- The `R`-algebra map `R[X]/p → R'[X]/(p.map)`. -/
def adjoinRootMapAlgHom : AdjoinRoot p →ₐ[R] AdjoinRoot (p.map (algebraMap R R')) :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId R _) (AdjoinRoot.root _)
    (aeval_root_map_algebraMap p)

/-- Adjoining a root commutes with base change. -/
def adjoinRootBaseChange :
    R' ⊗[R] AdjoinRoot p ≃ₐ[R'] AdjoinRoot (p.map (algebraMap R R')) :=
  .ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId R' _) (adjoinRootMapAlgHom p)
      fun _ _ => .all _ _)
    (AdjoinRoot.liftAlgHom _ (Algebra.TensorProduct.includeLeft) (1 ⊗ₜ AdjoinRoot.root p)
      (eval₂_includeLeft_one_tmul_root p))
    (by
      apply AdjoinRoot.algHom_ext
      have h1 : adjoinRootMapAlgHom p (AdjoinRoot.root p) = AdjoinRoot.root (p.map (algebraMap R R')) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      simp [h1])
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · apply AlgHom.restrictScalars_injective R
        apply AdjoinRoot.algHom_ext
        have h1 : adjoinRootMapAlgHom p (AdjoinRoot.root p) = AdjoinRoot.root (p.map (algebraMap R R')) :=
          AdjoinRoot.liftAlgHom_root _ _ _ _
        simp [h1])

lemma adjoinRootMapAlgHom_of (r : R) :
    adjoinRootMapAlgHom (R' := R') p (AdjoinRoot.of p r) = algebraMap R _ r :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ r

/-- Adjoining a root of a polynomial is a pushout square of commutative rings. -/
lemma isPushout_adjoinRoot :
    IsPushout (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))
      (CommRingCat.ofHom (algebraMap R' (AdjoinRoot (p.map (algebraMap R R')))))
      (CommRingCat.ofHom (adjoinRootMapAlgHom p).toRingHom) := by
  refine (CommRingCat.isPushout_tensorProduct R R' (AdjoinRoot p)).of_iso (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (adjoinRootBaseChange p).toRingEquiv.toCommRingCatIso (by simp)
    (by simp) ?_ ?_
  · ext r
    simp [adjoinRootBaseChange]
  · refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp [adjoinRootBaseChange]

/-- `isPushout_adjoinRoot` with the base-changed polynomial given as `q`. -/
lemma exists_isPushout_adjoinRoot (q : R'[X]) (hq : p.map (algebraMap R R') = q) :
    ∃ g : AdjoinRoot p →+* AdjoinRoot q,
      IsPushout (CommRingCat.ofHom (algebraMap R R'))
        (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))
        (CommRingCat.ofHom (algebraMap R' (AdjoinRoot q))) (CommRingCat.ofHom g) := by
  subst hq
  exact ⟨_, isPushout_adjoinRoot p⟩

end BaseChange

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
/-- **The double cover is stable under base change.** `Spec A'[Y]/(Y² - φ G)` is the pullback of
`Spec A[Y]/(Y² - G)` along `Spec A' → Spec A`. -/
theorem exists_isPullback_coverHom {A' : Type u} [CommRing A'] (φ : A →+* A') :
    ∃ g' : Spec (.of (Ring (φ G))) ⟶ Spec (.of (Ring G)),
      IsPullback g' (coverHom (φ G)) (coverHom G) (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra A A' := φ.toAlgebra
  obtain ⟨g, hg⟩ := exists_isPushout_adjoinRoot (R' := A') (poly G) (poly (φ G))
    (by simp [poly, Algebra.smul_def]; rfl)
  exact ⟨Spec.map (CommRingCat.ofHom g), isPullback_SpecMap_of_isPushout _ _ _ _ hg.flip⟩

omit [ConnectedSpace (Spec (.of A))] [AlgebraicGeometry.IsNoetherian (Spec (.of A))] in
instance isFinite_coverHom : IsFinite (coverHom G) := inferInstance

/-- **Compatibility with pullback.** For a ring map `φ : A → A'` between rings with connected
spectrum, the inverse image of `L_G` along `Spec A' → Spec A` is `L_{φ G}`.  (Base change to `k̄` and
restriction to opens are special cases.) -/
theorem nonempty_inverseImage_kummerSheaf_iso {A' : Type u} [CommRing A']
    [ConnectedSpace (Spec (.of A'))] (hX' : schemeSizeBelow B.cutoff (Spec (.of A')))
    (x' : GeometricPoint (Spec (.of A'))) (φ : A →+* A') :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1)))
        (Spec.map (CommRingCat.ofHom φ))).obj (kummerSheaf B hX x ℓ G) ≅
      kummerSheaf B hX' x' ℓ (φ G)) := by
  obtain ⟨g', hg'⟩ := exists_isPullback_coverHom (G := G) φ
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod (ℓ ^ (0 + 1)))
    (π G) (Spec.map (CommRingCat.ofHom φ)) g' (coverHom (φ G)) hg'
    (trivialSheaf B hX x ℓ)
  obtain ⟨e₂⟩ := nonempty_inverseImage_trivialSheaf_iso B hX x ℓ hX' x' φ
  exact ⟨e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom (φ G)) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom (φ G))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom (φ G))).unit.naturality
      e₂.hom).symm⟩


end ChowlaDraft.KummerBridge
