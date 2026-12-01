module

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
# Kummer bridge: the double cover and its geometric fibre

Definitions of the quadratic Kummer sheaf `L_G` (the cokernel of the adjunction unit
`Λ_X → π_* π⁻¹ Λ_X`) and of the sign module, together with the analysis of the geometric fibre of
the double cover `π : Spec A[Y]/(Y² - G) → Spec A` as a `π₁`-set with two points (swapped by
`Y ↦ -Y`).

## Main results

* `ChowlaDraft.KummerBridge.kummerSheaf`: `L_G`.
* `ChowlaDraft.KummerBridge.exists_iso_unit_eq_lisse_permConst_of_connected`: for `Y` connected, the
  adjunction unit is the lisse sheaf attached to the permutation module.
* `ChowlaDraft.KummerBridge.smul_fibre_eq_of_not_connected`: `π₁` fixes the fibre points when `Y` is
  disconnected.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.GroupCohomology

universe u

namespace ChowlaDraft.KummerBridge

open QuadraticCover


/-- Abstract nonsense: if `u ≫ e = c` with `e` an isomorphism and `c` has cokernel cofork `π` then
`coker u ≅` the target of `π`. -/
theorem nonempty_cokernel_iso_of_comp_iso {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Abelian C] {W X Y Z : C} (u : W ⟶ X) (e : X ≅ Y) {c : W ⟶ Y}
    (he : u ≫ e.hom = c) (π : Y ⟶ Z) (w : c ≫ π = 0)
    (h : CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ (f := c) π w)) :
    Nonempty (CategoryTheory.Limits.cokernel u ≅ Z) :=
  ⟨((CategoryTheory.Limits.cokernelCompIsIso u e.hom).symm ≪≫
      CategoryTheory.Limits.cokernelIsoOfEq he) ≪≫
    CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso
      (CategoryTheory.Limits.cokernelIsCokernel c) h⟩

variable (B : BigEtaleSite.{u}) {A : Type u} [CommRing A] [ConnectedSpace (Spec (.of A))]
  (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
  (x : GeometricPoint (Spec (.of A))) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The trivial lisse `ℤ/ℓ`-sheaf on `Spec A`. -/
def trivialSheaf : EtaleModules.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec (.of A)) :=
  (lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod (ℓ ^ (0 + 1)))).obj
    (haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
     trivialContinuousModule (ℓ ^ (0 + 1)))

variable (G : A)

/-- The double cover `π : Spec A[Y]/(Y² - G) → Spec A`. -/
abbrev π : Spec (.of (Ring G)) ⟶ Spec (.of A) := coverHom G

/-- **The quadratic Kummer sheaf `L_G`** (mod `ℓ`): the cokernel of the adjunction unit
`Λ_X ⟶ π_* π⁻¹ Λ_X = π_* Λ_Y`.  For `ℓ` odd this is the `(-1)`-eigensheaf of the involution
`Y ↦ -Y` on `π_* Λ_Y`, i.e. `ker (1 + σ)`. -/
def kummerSheaf : EtaleModules.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec (.of A)) :=
  Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (π G)).unit.app
    (trivialSheaf B hX x ℓ))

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

/-- The level `0` module of the integral model of `ρ_G`: `ℤ/ℓ` with `π₁` acting by the sign
character. -/
abbrev signModule : FiniteTypeContinuousModule.{0, u + 1, u + 1} (ZMod (ℓ ^ (0 + 1)))
    (EtaleFundamentalGroup (Spec (.of A)) x) :=
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  levelModule.{u + 1, u + 1} (quadraticIntegralCharacter h2 hG x ℓ)
    (continuous_quadraticIntegralCharacter h2 hG x ℓ) (0 + 1)

/-- The geometric fibre of the double cover `π` over `x̄`, a finite `π₁`-set. -/
abbrev coverFibre : Type u := (finiteEtaleFiberFunctor x).obj (cover G h2 hG)

/-- The geometric fibre of `π` is finite. -/
instance fintypeCoverFibre : Fintype (coverFibre x h2 hG) :=
  haveI : Finite (coverFibre x h2 hG) := finite_finiteEtaleFiber _ _
  Fintype.ofFinite _

/-- The stabilizers of the points of the geometric fibre are open. -/
lemma isOpen_stabilizer_coverFibre (z : coverFibre x h2 hG) :
    IsOpen (MulAction.stabilizer (EtaleFundamentalGroup (Spec (.of A)) x) z :
      Set (EtaleFundamentalGroup (Spec (.of A)) x)) :=
  EtaleFundamentalGroup.isOpen_coe_of_isOpenSubgroup ⟨_, z, rfl⟩

/-- **The adjunction unit is `ℱ_{permConst}`, `Y` connected.** -/
theorem exists_iso_unit_eq_lisse_permConst_of_connected
    [ConnectedSpace (Spec (.of (Ring G)))] :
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
  have : IsFinite (π G) := QuadraticCover.isFinite_coverHom (G := G)
  have hfin : finiteEtale (π G) := ⟨inferInstance, etale_coverHom h2 hG⟩
  have hV : schemeSizeBelow B.cutoff (Spec (.of (Ring G))) :=
    schemeSizeBelow_of_locallyOfFiniteType B (π G) hX
  let Xs : B.Scheme := ⟨Spec (.of A), hX⟩
  let Vs : B.Scheme := ⟨Spec (.of (Ring G)), hV⟩
  let g : Vs ⟶ Xs := ObjectProperty.homMk (π G)
  haveI : IsFinite (B.inclusion.map g) := inferInstanceAs (IsFinite (π G))
  haveI : Etale (B.inclusion.map g) := etale_coverHom h2 hG
  haveI : ConnectedSpace Vs.1 := ‹ConnectedSpace (Spec (.of (Ring G)))›
  obtain ⟨p⟩ := nonempty_fiber (G := G) h2 hG x
  obtain ⟨y, hy⟩ : ∃ y : GeometricPoint (Spec (.of (Ring G))), y.map (π G) = x :=
    ⟨⟨x.residueField, p.1⟩, by cases x; simp only [GeometricPoint.map]; congr 1; exact p.2⟩
  subst hy
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : Fintype ((finiteEtaleFiberFunctor (y.map g.hom)).obj (finiteEtaleOverSource hfin)) :=
    fintypeCoverFibre (y.map (π G)) h2 hG
  exact exists_iso_unit_eq_lisseEtaleSheaf_permConst B g y (ℓ ^ (0 + 1)) hfin
    (isOpen_stabilizer_coverFibre (y.map (π G)) h2 hG)

/-- Abstract nonsense: an additive functor `F` transports "`u ≫ e = diagonal`" with
`e : S ≅ F T ⊞ F T` and "`c ≫ φ = diagonal`" with `φ : P ≅ T ⊞ T` to an isomorphism `S ≅ F P`
under `F T`. -/
theorem exists_iso_comp_eq_map_of_biprod {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Limits.HasBinaryBiproducts C] [Limits.HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive] {T P : C} (c : T ⟶ P) (φ : P ≅ T ⊞ T)
    (hφ : c ≫ φ.hom = Limits.biprod.lift (𝟙 _) (𝟙 _)) {S : D} (u : F.obj T ⟶ S)
    (e : S ≅ F.obj T ⊞ F.obj T) (he : u ≫ e.hom = Limits.biprod.lift (𝟙 _) (𝟙 _)) :
    ∃ e' : S ≅ F.obj P, u ≫ e'.hom = F.map c := by
  haveI : Limits.PreservesBinaryBiproducts F :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts F
  refine ⟨e ≪≫ (F.mapBiprod T T).symm ≪≫ F.mapIso φ.symm, ?_⟩
  have h1 : F.map c ≫ F.map φ.hom ≫ (F.mapBiprod T T).hom = Limits.biprod.lift (𝟙 _) (𝟙 _) := by
    rw [← F.map_comp_assoc, hφ]
    apply Limits.biprod.hom_ext
    · rw [Category.assoc, Functor.mapBiprod_hom, Limits.biprod.lift_fst, Limits.biprod.lift_fst,
        ← F.map_comp, Limits.biprod.lift_fst, F.map_id]
    · rw [Category.assoc, Functor.mapBiprod_hom, Limits.biprod.lift_snd, Limits.biprod.lift_snd,
        ← F.map_comp, Limits.biprod.lift_snd, F.map_id]
  have h3 : F.map c = Limits.biprod.lift (𝟙 _) (𝟙 _) ≫ (F.mapBiprod T T).inv ≫ F.map φ.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id]
  rw [h3]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, ← Category.assoc]
  rw [he]; rfl

section Fibre

/-- A chosen base point of the geometric fibre. -/
def fibreBase : coverFibre x h2 hG := (nonempty_fiber h2 hG x).some

/-- The nontrivial deck transformation on the geometric fibre. -/
def fibreSwap : coverFibre x h2 hG → coverFibre x h2 hG :=
  (finiteEtaleFiberFunctor x).map ((torsorCover G h2 hG).τ 1)

/-- The other point of the geometric fibre. -/
def fibreOther : coverFibre x h2 hG := fibreSwap x h2 hG (fibreBase x h2 hG)

lemma map_τ_zero_fibre (y : coverFibre x h2 hG) :
    (finiteEtaleFiberFunctor x).map ((torsorCover G h2 hG).τ 0) y = y := by
  have := (torsorCover G h2 hG).map_τ_add (s := x) 0 0 y
  rw [zero_add] at this
  have h0 := (torsorCover G h2 hG).τ_zero
  rw [h0] at *
  simp only [Functor.map_id] at *
  rfl

lemma fibre_eq_base_or_other (y : coverFibre x h2 hG) :
    y = fibreBase x h2 hG ∨ y = fibreOther x h2 hG := by
  have h := (torsorCover G h2 hG).map_τ_fiberDiff (fibreBase x h2 hG) y
  generalize (torsorCover G h2 hG).fiberDiff (fibreBase x h2 hG) y = a at h
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases this a with rfl | rfl
  · left
    exact h.symm.trans (map_τ_zero_fibre x h2 hG _)
  · right
    exact h.symm

lemma fibreOther_ne_base : fibreOther x h2 hG ≠ fibreBase x h2 hG := by
  intro h
  have h1 := (torsorCover G h2 hG).fiberDiff_eq (a := (1 : ZMod 2)) (p := fibreBase x h2 hG) h
  have h0 := (torsorCover G h2 hG).fiberDiff_eq (a := (0 : ZMod 2)) (p := fibreBase x h2 hG)
    (q := fibreBase x h2 hG) (map_τ_zero_fibre x h2 hG _)
  have := h1.symm.trans h0
  exact absurd this (by decide)

lemma smul_fibre_cases (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    (σ • fibreBase x h2 hG = fibreBase x h2 hG ∧ σ • fibreOther x h2 hG = fibreOther x h2 hG ∧
      quadraticSign h2 hG x σ = 1) ∨
    (σ • fibreBase x h2 hG = fibreOther x h2 hG ∧ σ • fibreOther x h2 hG = fibreBase x h2 hG ∧
      quadraticSign h2 hG x σ = -1) := by
  have key : ∀ y : coverFibre x h2 hG, σ • y = (finiteEtaleFiberFunctor x).map
      ((torsorCover G h2 hG).τ
      (Multiplicative.toAdd ((torsorCover G h2 hG).character x (fibreBase x h2 hG) σ))) y :=
    fun y => (torsorCover G h2 hG).smul_eq_character x (fibreBase x h2 hG) σ y
  have hs : quadraticSign h2 hG x σ = QuadraticCover.signHom ((torsorCover G h2 hG).character x
      (fibreBase x h2 hG) σ) := rfl
  generalize (torsorCover G h2 hG).character x (fibreBase x h2 hG) σ = c at key hs
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases this (Multiplicative.toAdd c) with h | h
  all_goals rw [h] at key
  all_goals rw [show c = Multiplicative.ofAdd (Multiplicative.toAdd c) from rfl, h] at hs
  · left
    refine ⟨?_, ?_, ?_⟩
    · rw [key]; exact map_τ_zero_fibre x h2 hG _
    · rw [key]; exact map_τ_zero_fibre x h2 hG _
    · rw [hs]; simp [QuadraticCover.signHom]
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [key]; rfl
    · rw [key]
      have h2' := (torsorCover G h2 hG).map_τ_add (s := x) 1 1 (fibreBase x h2 hG)
      refine h2'.symm.trans ?_
      rw [show (1 + 1 : ZMod 2) = 0 from by decide]
      exact map_τ_zero_fibre x h2 hG _
    · rw [hs]; simp [QuadraticCover.signHom]

end Fibre

section Disconnected

/-- If the double cover `Y` is disconnected, then `π₁(X, x)` fixes every point of the geometric
fibre: a swap would make the fibre a transitive `π₁`-set, forcing `Y` to be connected. -/
lemma smul_fibre_eq_of_not_connected [ConnectedSpace (Spec (.of A))]
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G))))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) (y : coverFibre x h2 hG) : σ • y = y := by
  rcases smul_fibre_cases x h2 hG σ with ⟨h1, h2', -⟩ | ⟨h1, h2', -⟩
  · rcases fibre_eq_base_or_other x h2 hG y with rfl | rfl <;> assumption
  · exfalso
    apply hc
    have : IsGaloisCategory (setValuedFiberFunctor
        (finiteEtaleFiberFintypeFunctor (Spec (.of A)) x)) :=
      Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor x
    have htrans : ∀ a b : coverFibre x h2 hG, ∃ g : EtaleFundamentalGroup (Spec (.of A)) x,
        g • a = b := by
      intro a b
      rcases fibre_eq_base_or_other x h2 hG a with rfl | rfl <;>
        rcases fibre_eq_base_or_other x h2 hG b with rfl | rfl
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨σ, h1⟩
      · exact ⟨σ, h2'⟩
      · exact ⟨1, one_smul _ _⟩
    have : Nonempty ((finiteEtaleFiberFintypeFunctor (Spec (.of A)) x).obj (cover G h2 hG)) :=
      ⟨fibreBase x h2 hG⟩
    have : MulAction.IsPretransitive (Aut (finiteEtaleFiberFintypeFunctor (Spec (.of A)) x))
        ((finiteEtaleFiberFintypeFunctor (Spec (.of A)) x).obj (cover G h2 hG)) := ⟨fun (a b : coverFibre x h2 hG) => by
      obtain ⟨g, hg⟩ := htrans a b
      refine ⟨(autMulEquivEtaleFundamentalGroup (Spec (.of A)) x).symm g, ?_⟩
      have h := congrArg (fun τ : EtaleFundamentalGroup (Spec (.of A)) x => τ • a)
        ((autMulEquivEtaleFundamentalGroup (Spec (.of A)) x).apply_symm_apply g)
      exact h.trans hg⟩
    exact connectedSpace_left_of_isConnected (cover G h2 hG)
      (CategoryTheory.isConnected_of_fiber_pretransitive
        (finiteEtaleFiberFintypeFunctor (Spec (.of A)) x) (cover G h2 hG))

end Disconnected

end ChowlaDraft.KummerBridge
