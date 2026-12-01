module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge.Cover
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
# Kummer bridge: identification of `L_G` with the sheaf of the sign module

The split (disconnected) case and the connected case of the cover `Y → X` are combined to show that
the adjunction unit is a lisse permutation-module map and that `L_G` is the lisse sheaf attached to
the sign module.

## Main results

* `ChowlaDraft.KummerBridge.exists_iso_unit_eq_lisse_permConst`: the adjunction unit is a
  lisse permutation-constant map.
* `ChowlaDraft.KummerBridge.nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule`: `L_G ≅ ℱ(signModule)`.
* `ChowlaDraft.KummerBridge.nonempty_levelZero_iso_kummerSheaf`: the level `0` of the ℓ-adic sheaf of
  the quadratic character is `L_G`.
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


/-- **Algebra of the disconnected case**: if `Y = Spec A[Y]/(Y² - G)` is disconnected (`A`
connected) then `G = u²` with `2`, `u` units, and the two sections `Y ↦ ±u` exhibit `Y ≅ X ⊔ X`
over `X`: they are open immersions, sections of `π`, and `coprod.desc i₁ i₂` is an isomorphism. -/
theorem exists_sections_of_not_connected
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G)))) :
    ∃ i₁ i₂ : Spec (.of A) ⟶ Spec (.of (Ring G)), IsOpenImmersion i₁ ∧ IsOpenImmersion i₂ ∧
      i₁ ≫ π G = 𝟙 _ ∧ i₂ ≫ π G = 𝟙 _ ∧ IsIso (Limits.coprod.desc i₁ i₂) :=
  exists_sections_of_not_connected_aux hc

/-- **Sheaf side of a split cover**: if `π : Y ⟶ X` has two open-immersion sections `i₁ i₂`
with `Y = i₁(X) ⊔ i₂(X)`, then `π_* π⁻¹ T ≅ T ⊞ T` with the adjunction unit the diagonal. -/
theorem exists_iso_unit_eq_biprod_lift_of_split {X Y : Scheme.{u}} (g : Y ⟶ X)
    (i₁ i₂ : X ⟶ Y) [IsOpenImmersion i₁] [IsOpenImmersion i₂] (h₁ : i₁ ≫ g = 𝟙 _)
    (h₂ : i₂ ≫ g = 𝟙 _) [IsIso (Limits.coprod.desc i₁ i₂)]
    (T : EtaleModules.{u, 0} (ZMod (ℓ ^ (0 + 1))) X) :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) g).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) g).obj T) ≅ T ⊞ T,
      (etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) g).unit.app T ≫ e.hom =
        Limits.biprod.lift (𝟙 _) (𝟙 _) := by
  set Λ := ZMod (ℓ ^ (0 + 1))
  set η := (etaleModuleInverseImageAdj.{u, 0} Λ g).unit.app T
  set A := (etaleModuleInverseImage.{u, 0} Λ g).obj T
  haveI := isIso_unit_comp_splitRestrictionMap g i₁ h₁ Λ T
  haveI := isIso_unit_comp_splitRestrictionMap g i₂ h₂ Λ T
  haveI := isIso_splitRestrictionMap_biprod_lift g i₁ i₂ h₁ h₂ Λ A
  refine ⟨asIso (Limits.biprod.lift (splitRestrictionMap g i₁ h₁ Λ A)
      (splitRestrictionMap g i₂ h₂ Λ A)) ≪≫
    Limits.biprod.mapIso (asIso (η ≫ splitRestrictionMap g i₁ h₁ Λ A)).symm
      (asIso (η ≫ splitRestrictionMap g i₂ h₂ Λ A)).symm, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Limits.biprod.mapIso_hom, Iso.symm_hom, asIso_inv]
  rw [← Category.assoc, Limits.biprod.comp_lift, Limits.biprod.lift_map,
    IsIso.hom_inv_id, IsIso.hom_inv_id]
  rfl

/-- **Disconnected case, sheaf side**: if `Y = Spec A[Y]/(Y² - G)` is disconnected then `Y ≅ X ⊔ X`
over `X` and `π_* π⁻¹ Λ_X ≅ Λ_X ⊞ Λ_X` with the adjunction unit the diagonal. -/
theorem exists_iso_unit_eq_biprod_lift_of_not_connected
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G)))) :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
          (trivialSheaf B hX x ℓ)) ≅
      trivialSheaf B hX x ℓ ⊞ trivialSheaf B hX x ℓ,
      (etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).unit.app
          (trivialSheaf B hX x ℓ) ≫ e.hom =
        Limits.biprod.lift (𝟙 _) (𝟙 _) := by
  obtain ⟨i₁, i₂, _, _, h₁, h₂, _⟩ := exists_sections_of_not_connected (G := G) hc
  exact exists_iso_unit_eq_biprod_lift_of_split ℓ (π G) i₁ i₂ h₁ h₂ (trivialSheaf B hX x ℓ)

/-- **Disconnected case, module side**: if `Y` is disconnected the permutation module of the
geometric fibre (two `π₁`-fixed points) is `Λ ⊕ Λ` with `permConst` the diagonal. -/
theorem exists_iso_permModule_biprod_of_not_connected
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G)))) :
    haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    ∃ φ : permModule (ℓ ^ (0 + 1)) PUnit.{u + 2} (isOpen_stabilizer_coverFibre x h2 hG) ≅
        trivialContinuousModule (ℓ ^ (0 + 1)) ⊞ trivialContinuousModule (ℓ ^ (0 + 1)),
      permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG) ≫ φ.hom =
        Limits.biprod.lift (𝟙 _) (𝟙 _) := by
  classical
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  set m := ℓ ^ (0 + 1)
  have hall := smul_fibre_eq_of_not_connected x h2 hG hc
  let hY := isOpen_stabilizer_coverFibre x h2 hG
  set p₀ := fibreBase x h2 hG
  set q := fibreOther x h2 hG
  have hq : q ≠ p₀ := fibreOther_ne_base x h2 hG
  let ev : coverFibre x h2 hG → (permModule m PUnit.{u + 2} hY ⟶
      trivialContinuousModule m) := fun a =>
    finiteTypeContinuousModuleHomMk m
      { toFun := fun φ => ⟨φ.down a PUnit.unit⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun g φ => by
        apply ULift.ext
        change φ.down (g⁻¹ • a) PUnit.unit = φ.down a PUnit.unit
        rw [hall])
  let inc : coverFibre x h2 hG → (trivialContinuousModule m ⟶
      permModule m PUnit.{u + 2} hY) := fun a =>
    finiteTypeContinuousModuleHomMk m
      { toFun := fun c => ⟨fun y _ => if y = a then c.down else 0⟩
        map_add' := fun c d => by
          apply ULift.ext; funext y r
          change (if y = a then c.down + d.down else 0) =
            (if y = a then c.down else 0) + (if y = a then d.down else 0)
          split_ifs <;> simp
        map_smul' := fun c d => by
          apply ULift.ext; funext y r
          change (if y = a then c * d.down else 0) = c * (if y = a then d.down else 0)
          split_ifs <;> simp }
      (fun g c => by
        apply ULift.ext; funext y r
        change (if y = a then c.down else 0) = (if g⁻¹ • y = a then c.down else 0)
        rw [hall g⁻¹ y])
  have h_inc_ev : ∀ a b, inc a ≫ ev b = if a = b then 𝟙 _ else 0 := by
    intro a b
    apply finiteTypeContinuousModule_hom_ext
    intro c
    by_cases h : a = b
    · subst h
      rw [if_pos rfl]
      apply ULift.ext
      change (if a = a then c.down else 0) = c.down
      simp
    · rw [if_neg h]
      apply ULift.ext
      change (if b = a then c.down else 0) = 0
      simp [Ne.symm h]
  have hsum : ev p₀ ≫ inc p₀ + ev q ≫ inc q = 𝟙 _ := by
    apply finiteTypeContinuousModule_hom_ext
    intro φ
    apply ULift.ext
    funext y r
    change (if y = p₀ then φ.down p₀ PUnit.unit else 0) +
      (if y = q then φ.down q PUnit.unit else 0) = φ.down y r
    rcases fibre_eq_base_or_other x h2 hG y with rfl | rfl
    · rw [if_pos rfl, if_neg hq.symm, add_zero]
    · rw [if_neg hq, if_pos rfl, zero_add]
  refine ⟨
    { hom := Limits.biprod.lift (ev p₀) (ev q)
      inv := Limits.biprod.desc (inc p₀) (inc q)
      hom_inv_id := by rw [Limits.biprod.lift_desc]; exact hsum
      inv_hom_id := by
        apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext <;>
          (simp [h_inc_ev, hq, hq.symm] <;> rfl) }, ?_⟩
  apply Limits.biprod.hom_ext
  · simp only [Category.assoc, Limits.biprod.lift_fst]
    apply finiteTypeContinuousModule_hom_ext
    intro c
    apply ULift.ext
    rfl
  · simp only [Category.assoc, Limits.biprod.lift_snd]
    apply finiteTypeContinuousModule_hom_ext
    intro c
    apply ULift.ext
    rfl

/-- **The adjunction unit is `ℱ_{permConst}`, `Y` disconnected** (`G` is a square, `Y ≅ X ⊔ X`). -/
theorem exists_iso_unit_eq_lisse_permConst_of_not_connected
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G)))) :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
          (trivialSheaf B hX x ℓ)) ≅
      (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj
        (haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
         permModule (ℓ ^ (0 + 1)) PUnit.{u + 2} (isOpen_stabilizer_coverFibre x h2 hG)),
      (etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).unit.app
          (trivialSheaf B hX x ℓ) ≫ e.hom =
        (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).map
          (haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
           permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG)) := by
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : Finite (ZMod (ℓ ^ (0 + 1))) := Finite.of_fintype _
  haveI : HasSheafify (SmallEtale.topology B (Spec (.of A)) hX)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1)))) :=
    Stacks.ConstantSheaf.hasSheafify_moduleCat.{u + 1, u, 0, u + 1} _ _
  obtain ⟨e, he⟩ := exists_iso_unit_eq_biprod_lift_of_not_connected B hX x ℓ (G := G) hc
  obtain ⟨φ, hφ⟩ := exists_iso_permModule_biprod_of_not_connected x ℓ h2 hG hc
  haveI : (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).Additive :=
    Stacks.EtaleCohomology.additive_lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x _
  exact exists_iso_comp_eq_map_of_biprod _ _ φ hφ _ e he

/-- **The adjunction unit is `ℱ_{permConst}`** (SS21-BR1a).  The unit `Λ_X → π_* π⁻¹ Λ_X` of the
Kummer cover `π` is, under `π_* π⁻¹ Λ_X ≅ ℱ_{Λ[fibre of π]}`, the lisse sheaf of the constants
`permConst : Λ → Λ[fibre]`.  For `Y` connected this is
`nonempty_lisseEtaleSheaf_permModule_iso` plus Tag 0DV6
(`nonempty_lisseEtaleSheaf_comp_etaleModuleInverseImage_iso`) and the Frobenius reciprocity
`resTrivialHomEquiv` (the constants correspond to the identity); for `Y ≅ X ⊔ X` (`G` a square)
direct. -/
theorem exists_iso_unit_eq_lisse_permConst :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).obj
          (trivialSheaf B hX x ℓ)) ≅
      (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj
        (haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
         permModule (ℓ ^ (0 + 1)) PUnit.{u + 2} (isOpen_stabilizer_coverFibre x h2 hG)),
      (etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).unit.app
          (trivialSheaf B hX x ℓ) ≫ e.hom =
        (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).map
          (haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
           permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG)) := by
  by_cases hc : ConnectedSpace (Spec (.of (Ring G)))
  · exact exists_iso_unit_eq_lisse_permConst_of_connected B hX x ℓ h2 hG
  · exact exists_iso_unit_eq_lisse_permConst_of_not_connected B hX x ℓ h2 hG hc


/-- **The cokernel of the constants is the sign module** (SS21-BR1b).  There is a `π₁`-equivariant
surjection `b : Λ[fibre of π] → Λ_sign` (for `ℓ` odd, `φ ↦ φ(p) - φ(τ₁ p)` for any `p` in the
fibre; `τ₁` the nontrivial deck transformation) whose kernel is the image of `permConst`;
the `π₁`-action on the fibre is through `quadraticSign` (`torsorCover.character`). -/
theorem exists_exact_permConst_signModule :
    haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    ∃ b : permModule (ℓ ^ (0 + 1)) PUnit.{u + 2} (isOpen_stabilizer_coverFibre x h2 hG) ⟶
        signModule x ℓ h2 hG,
      permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG) ≫ b = 0 ∧
      Function.Surjective b.hom.hom.hom.hom.hom ∧
      ∀ y, b.hom.hom.hom.hom.hom y = 0 → ∃ z,
        (permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG)).hom.hom.hom.hom.hom z = y := by
  classical
  set p₀ := fibreBase x h2 hG
  set q := fibreOther x h2 hG
  have hq : q ≠ p₀ := fibreOther_ne_base x h2 hG
  let bl : (permModule (ℓ ^ (0 + 1)) PUnit.{u + 2} (isOpen_stabilizer_coverFibre x h2 hG)).obj.obj.obj.V
      →ₗ[ZMod (ℓ ^ (0 + 1))] (signModule x ℓ h2 hG).obj.obj.obj.V :=
    { toFun := fun φ => ⟨fun _ => φ.down p₀ PUnit.unit - φ.down q PUnit.unit⟩
      map_add' := fun φ ψ => by
        apply ULift.ext; funext i
        change (φ.down p₀ PUnit.unit + ψ.down p₀ PUnit.unit) -
          (φ.down q PUnit.unit + ψ.down q PUnit.unit) =
          (φ.down p₀ PUnit.unit - φ.down q PUnit.unit) +
          (ψ.down p₀ PUnit.unit - ψ.down q PUnit.unit)
        ring
      map_smul' := fun c φ => by
        apply ULift.ext; funext i
        change c * φ.down p₀ PUnit.unit - c * φ.down q PUnit.unit = c * _
        ring }
  refine ⟨finiteTypeContinuousModuleHomMk _ bl ?_, ?_, ?_, ?_⟩
  · intro g φ
    apply ULift.ext; funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change φ.down (g⁻¹ • p₀) PUnit.unit - φ.down (g⁻¹ • q) PUnit.unit =
      (Matrix.mulVec ((quadraticIntegralCharacter h2 hG x ℓ g).val.map
        (PadicInt.toZModPow (0 + 1)))
        (fun _ : Fin 1 => φ.down p₀ PUnit.unit - φ.down q PUnit.unit)) 0
    have hmat : quadraticIntegralCharacter h2 hG x ℓ g =
        Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℤ_[ℓ])).toMonoidHom
          (quadraticSign h2 hG x g) := rfl
    rcases smul_fibre_cases x h2 hG g with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
    · have e1 : g⁻¹ • p₀ = p₀ := by rw [inv_smul_eq_iff]; exact h1.symm
      have e2 : g⁻¹ • q = q := by rw [inv_smul_eq_iff]; exact h2'.symm
      rw [e1, e2]
      rw [hmat, h3]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · have e1 : g⁻¹ • p₀ = q := by rw [inv_smul_eq_iff]; exact h2'.symm
      have e2 : g⁻¹ • q = p₀ := by rw [inv_smul_eq_iff]; exact h1.symm
      rw [e1, e2]
      rw [hmat, h3]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · apply finiteTypeContinuousModule_hom_ext
    intro c
    apply ULift.ext; funext i
    change c.down - c.down = 0
    simp
  · intro v
    refine ⟨⟨fun y _ => if y = p₀ then v.down 0 else 0⟩, ?_⟩
    apply ULift.ext; funext i
    change (if p₀ = p₀ then v.down 0 else 0) - (if q = p₀ then v.down 0 else 0) = _
    simp [hq, Subsingleton.elim i 0]
  · intro y hy
    have hy' : y.down p₀ PUnit.unit = y.down q PUnit.unit := by
      have := congrArg (fun w => w.down 0) hy
      exact sub_eq_zero.1 this
    refine ⟨⟨y.down p₀ PUnit.unit⟩, ?_⟩
    apply ULift.ext; funext r a
    rcases fibre_eq_base_or_other x h2 hG r with rfl | rfl
    · rfl
    · exact hy'


/-- **Cokernel of the unit is the lisse sheaf of the sign module.** -/
theorem nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule :
    Nonempty (kummerSheaf B hX x ℓ G ≅
      (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj
        (signModule x ℓ h2 hG)) := by
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨e, he⟩ := exists_iso_unit_eq_lisse_permConst B hX x ℓ h2 hG
  obtain ⟨b, hb0, hbs, hbe⟩ := exists_exact_permConst_signModule x ℓ h2 hG
  have hcok := isColimitLisseEtaleSheafCokernelCofork.{u} (B := B) (X := ⟨Spec (.of A), hX⟩)
    (x := x) (Λ := ZMod (ℓ ^ (0 + 1)))
    (permConst (ℓ ^ (0 + 1)) (isOpen_stabilizer_coverFibre x h2 hG)) b hb0 hbs hbe
  exact nonempty_cokernel_iso_of_comp_iso _ e he _ _ hcok

section Bridge

attribute [local instance] discreteForget₂AddCommGrpCat
  Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

/-- **Bridge (SS21-BR).** The level `0` of `LAdicSheaf.representationSheaf` of the quadratic cover
character is isomorphic to the Kummer sheaf `L_G`. -/
theorem nonempty_levelZero_iso_kummerSheaf :
    Nonempty (Stacks.EtaleCohomology.LAdicSheaf.etaleLevel B ⟨Spec (.of A), hX⟩ ℓ
      (Stacks.EtaleCohomology.LAdicSheaf.representationSheaf B ⟨Spec (.of A), hX⟩ x
        (quadraticCoverCharacter h2 hG x ℓ) (continuous_quadraticCoverCharacter h2 hG x ℓ)) 0 ≅
      kummerSheaf B hX x ℓ G) := by
  obtain ⟨e⟩ := nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule B hX x ℓ h2 hG
  haveI := compactSpace_etaleFundamentalGroup (Spec (.of A)) x
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hlev : ∀ (ρ₁ ρ₂ : EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℤ_[ℓ])
      (h : ρ₁ = ρ₂) (h₁ : Continuous ρ₁) (h₂ : Continuous ρ₂),
      levelModule.{u + 1, u + 1} ρ₁ h₁ (0 + 1) = levelModule.{u + 1, u + 1} ρ₂ h₂ (0 + 1) := by
    intro ρ₁ ρ₂ h _ _
    subst h
    rfl
  refine ⟨?_ ≪≫ e.symm⟩
  refine eqToIso ?_
  have h1 := lisseSheaf_obj_levelModule B ⟨Spec (.of A), hX⟩ x
    (integralModel (quadraticCoverCharacter h2 hG x ℓ)
      (continuous_quadraticCoverCharacter h2 hG x ℓ))
    (continuous_integralModel _ _) (0 + 1)
  have h2' := hlev _ _ (integralModel_quadraticCoverCharacter h2 hG x ℓ)
    (continuous_integralModel _ _) (continuous_quadraticIntegralCharacter h2 hG x ℓ)
  exact (congrArg (SmallEtale.sheafEquiv B (Spec (.of A)) hX
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1))))).functor.obj h1.symm).trans
    (congrArg (fun M => (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj M) h2')

end Bridge


end ChowlaDraft.KummerBridge
