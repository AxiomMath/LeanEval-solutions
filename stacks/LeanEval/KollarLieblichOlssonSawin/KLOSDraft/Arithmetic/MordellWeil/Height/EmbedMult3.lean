module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult4
public import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.GlobalSections
public import StacksFrontier.AlgebraicGeometry.TwistedSectionModule.SliceSectionBridge
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologicalCriterion
public import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic

set_option maxSynthPendingDepth 3

/-!
# Mumford's step: `H¹(K ⊗ L^n) = 0` makes `Γ(L^c) ⊗ Γ(L^n) → Γ(L^{c+n})` onto (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Limits

namespace KLOS.MordellWeil.Height.EmbedMult

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem shortExact_kernelSequence_of_epi {A B : X.Modules} (p : A ⟶ B) (hp : Epi p) :
    (ShortComplex.kernelSequence p).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance hp

theorem isCoherent_free_of_finite' [IsLocallyNoetherian X] (ι : Type u) [Finite ι] :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules).IsCoherent := by
  have hqc : (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules).IsQuasicoherent := by
    show (∐ fun _ : ι => SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent
    exact Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_sigma _
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

theorem epi_step (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (M : X.Modules) [M.IsCoherent] (σ : M.GeneratingSections)
    (hσ : Finite σ.I) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Epi
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map
        (σ.π : Stacks.AmpleGlobalGeneration.freeModule X σ.I ⟶ M)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hL' : Scheme.Modules.IsAmple X L := Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X L hL
  have hπ : Epi (σ.π : Stacks.AmpleGlobalGeneration.freeModule X σ.I ⟶ M) := σ.epi
  have hS := shortExact_kernelSequence_of_epi (σ.π : Stacks.AmpleGlobalGeneration.freeModule X σ.I ⟶ M) hπ
  have hfree : (Stacks.AmpleGlobalGeneration.freeModule X σ.I).IsCoherent := by
    have := hσ
    exact isCoherent_free_of_finite' σ.I
  have hfree' : (SheafOfModules.free (R := X.ringCatSheaf) σ.I).IsCoherent := hfree
  have hK : (kernel (σ.π : Stacks.AmpleGlobalGeneration.freeModule X σ.I ⟶ M)).IsCoherent :=
    AlgebraicGeometry.CoherentAbelian.isCoherent_kernel _
  obtain ⟨n₀, hn₀⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f hL' _ hK
  refine ⟨n₀, fun n hn => ?_⟩
  have hvan := hn₀ n 1 hn Nat.one_pos
  have := Stacks.Cohomology.AmpleH1.epi_globalSections_map_tensorLeft_g X
    (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) hS hvan
  exact this


attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

section Lift

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The structure-ring presheaf of `X` is a sheaf (`Stacks.SheafInternalHom.isSheaf_structureRingPresheaf`). -/
abbrev hO0 (X : Scheme.{u}) := Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X

example (P M N : MC X) (g : M ⟶ N) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj P).map g =
      Stacks.SheafOfModules.sheafifyTensorHom X.presheaf (hO0 X) (𝟙 P) g := rfl

/-- The sheaf tensor product in the spelling of `tensorObjIso`. -/
abbrev STp (X : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
      (hO0 X)⟩ : Sheaf (Opens.grothendieckTopology X) CommRingCat)

theorem inv_comp_of_comp_hom {D : Type*} [Category D] {A B C E : D} (eN : A ≅ B) (eM : C ≅ E)
    (f : A ⟶ C) (g : B ⟶ E) (h : f ≫ eM.hom = eN.hom ≫ g) : eN.inv ≫ f = g ≫ eM.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- Tensoring on the left with `P`, as an endofunctor of `MC X`. -/
def tl (P : MC X) : MC X ⥤ MC X := (STp X).obj P

/-- The comparison of the monoidal tensor product with the sheaf tensor product. -/
def cmp (P N : MC X) : P ⊗ N ≅ (tl P).obj N :=
  Stacks.SheafOfModules.tensorObjIso X.presheaf (hO0 X) P N

theorem cmp_natural (P : MC X) {M N : MC X} (π : N ⟶ M) :
    (P ◁ π) ≫ (cmp P M).hom = (cmp P N).hom ≫ (tl P).map π := by
  have nat := Stacks.SheafOfModules.tensorObjIso_naturality X.presheaf (hO0 X) (𝟙 P) π
  rw [MonoidalCategory.id_tensorHom] at nat
  exact nat

open TopologicalSpace Opposite in
/-- Evaluation of morphisms out of the unit at the terminal open. -/
def EE (F : MC X) : (𝟙_ (MC X) ⟶ F) ≃+ F.val.obj (op ⊤) :=
  Stacks.SectionRingGeometric.unitHomAddEquiv isTerminalTop F

open TopologicalSpace Opposite in
theorem EE_comp {F G : MC X} (f : 𝟙_ (MC X) ⟶ F) (g : F ⟶ G) :
    EE G (f ≫ g) = ConcreteCategory.hom (g.val.app (op ⊤)) (EE F f) := rfl

open TopologicalSpace Opposite in
/-- Lifting a section along `P ◁ π`, from surjectivity on global sections of the sheaf tensor. -/
theorem exists_lift_whiskerLeft (P M N : MC X) (π : N ⟶ M)
    (hepi : Epi ((tl P ⋙ AlgebraicGeometry.moduleGlobalSections X).map π))
    (y : 𝟙_ (MC X) ⟶ P ⊗ M) : ∃ x : 𝟙_ (MC X) ⟶ P ⊗ N, x ≫ (P ◁ π) = y := by
  have hs := (ModuleCat.epi_iff_surjective _).1 hepi
  let y' := y ≫ (cmp P M).hom
  obtain ⟨z, hz⟩ := hs (EE _ y')
  let x₁ : 𝟙_ (MC X) ⟶ (tl P).obj N := (EE _).symm z
  have hx₁ : x₁ ≫ (tl P).map π = y' := by
    apply (EE _).injective
    rw [EE_comp]
    have h0 : EE ((tl P).obj N) x₁ = z := AddEquiv.apply_symm_apply _ _
    rw [h0]
    exact hz
  refine ⟨x₁ ≫ (cmp P N).inv, ?_⟩
  have nat' : (cmp P N).inv ≫ (P ◁ π) = (tl P).map π ≫ (cmp P M).inv :=
    inv_comp_of_comp_hom _ _ _ _ (cmp_natural P π)
  rw [Category.assoc, nat', ← Category.assoc, hx₁]
  simp [y']

/-- The sheaf-level step in `Hom(𝟙, -)`-form: there are finitely many sections `σ i` of `L^c` and
`n₀` such that for `n ≥ n₀` every section of `L^{n+c}` is `∑ᵢ vᵢ · σ i`. -/
theorem exists_sum_smul (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (c : ℕ)
    (hc : Stacks.AmpleEventualGeneration.IsFinGen (Stacks.Ample.tensorPowModule X L (c : ℤ))) :
    ∃ (I : Type u) (_ : Fintype I) (σ : I → Sec L c), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ t : Sec L (n + c),
      ∃ v : I → Sec L n, t = ∑ i, smul L (v i) (σ i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hc' : Stacks.AmpleEventualGeneration.IsFinGen (TP L c) :=
    hc.of_iso (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (c : ℤ)).symm
  obtain ⟨σ, hfin⟩ := hc'
  haveI hinv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (TP L c) :=
    inferInstance
  haveI hTPc : (show X.Modules from TP L c).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X (TP L c)
  obtain ⟨n₀, hn₀⟩ := epi_step f L hL (TP L c) σ hfin
  classical
  haveI : Fintype σ.I := Fintype.ofFinite σ.I
  refine ⟨σ.I, inferInstance, fun i => (TP L c).unitHomEquiv.symm (σ.s i), n₀, fun n hn t => ?_⟩
  have hepi : Epi (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (n : ℤ)) ⋙
        AlgebraicGeometry.moduleGlobalSections X).map
        (σ.π : Stacks.AmpleGlobalGeneration.freeModule X σ.I ⟶ TP L c)) := hn₀ n hn
  have hepi' : Epi ((tl (TP L n) ⋙ AlgebraicGeometry.moduleGlobalSections X).map
      (σ.π : SheafOfModules.free σ.I ⟶ TP L c)) := hepi
  let S := Stacks.SheafOfModules.Invertible.tensorPowerSystem X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L
  obtain ⟨x, hx⟩ := exists_lift_whiskerLeft (TP L n) (TP L c) (SheafOfModules.free σ.I) σ.π hepi'
    (t ≫ (S.mulIso n c).inv)
  have hπ : ∀ i, CategoryTheory.Limits.Sigma.ι (fun _ : σ.I => 𝟙_ (MC X)) i ≫ σ.π =
      (TP L c).unitHomEquiv.symm (σ.s i) := by
    intro i
    have h1 := congrFun ((TP L c).freeHomEquiv.apply_symm_apply σ.s) i
    have h2 : (TP L c).unitHomEquiv (SheafOfModules.ιFree i ≫ σ.π) = σ.s i := h1
    exact ((TP L c).unitHomEquiv.eq_symm_apply).2 h2
  obtain ⟨v, hv⟩ := exists_sum_secTensor (C := MC X) (I := σ.I) (P := TP L n) (M := TP L c)
    (fun i => (TP L c).unitHomEquiv.symm (σ.s i)) σ.π hπ x
  refine ⟨v, ?_⟩
  calc t = (t ≫ (S.mulIso n c).inv) ≫ (S.mulIso n c).hom := by simp
    _ = (x ≫ (TP L n ◁ σ.π)) ≫ (S.mulIso n c).hom := congrArg (fun w => w ≫ (S.mulIso n c).hom) hx.symm
    _ = (∑ i, secTensor (v i) ((TP L c).unitHomEquiv.symm (σ.s i))) ≫ (S.mulIso n c).hom := congrArg (fun w => w ≫ (S.mulIso n c).hom) hv
    _ = ∑ i, smul L (v i) ((TP L c).unitHomEquiv.symm (σ.s i)) := by
        rw [Preadditive.sum_comp]
        rfl

end Lift

end KLOS.MordellWeil.Height.EmbedMult

end
