module

public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.SectionsExact.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.RingTheory.Catenary.FormalFibresAssociatedDimension

set_option maxSynthPendingDepth 3

/-!
# Negative twists of an ample line bundle have no sections

On an integral proper `k`-scheme of dimension `≥ 1`, `Γ(X, L^j) = 0` for ample `L` and `j ≤ -1`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace

universe u

namespace KLOS.Ji.NegTwist

variable {X : Scheme.{u}}

open Stacks.SheafOfModules (sheafTensorMonoidal)

/-- The tensor product sheaf as monoidal structure on `X.Modules`. -/
local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- On an integral scheme of dimension `≥ 1` the local ring at a closed point is not a field. -/
theorem exists_ne_zero_mem_maximalIdeal_stalk [IsIntegral X] (hdim : 1 ≤ topologicalKrullDim X)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbot : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun t ht => hcon t ht
  have hgen : genericPoint X = x := by
    have hs : genericPoint X ⤳ x := genericPoint_specializes x
    have hmem : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]; exact hs
    obtain ⟨p, hp⟩ := hmem
    have hpc : p = IsLocalRing.closedPoint (X.presheaf.stalk x) := by
      apply PrimeSpectrum.ext
      have h1 : p.asIdeal ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
        IsLocalRing.le_maximalIdeal p.2.ne_top
      show p.asIdeal = IsLocalRing.maximalIdeal _
      rw [hbot] at h1 ⊢
      exact le_bot_iff.1 h1
    rw [← hp, hpc]
    exact Scheme.fromSpecStalk_closedPoint
  have hsub : Subsingleton X := by
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ closure {genericPoint X} := by
      rw [(genericPoint_spec X).def]; trivial
    have hb : b ∈ closure {genericPoint X} := by
      rw [(genericPoint_spec X).def]; trivial
    rw [hgen, hx.closure_eq] at ha hb
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  have : DiscreteTopology X := inferInstance
  have := topologicalKrullDim_zero_of_discreteTopology X
  exact absurd (hdim.trans this) (by decide)

private theorem mono_of_isIso' {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hf : IsIso f) :
    Mono f := by
  have := hf
  infer_instance

private theorem mono_map' {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.PreservesMonomorphisms] {A B : C} (f : A ⟶ B) (hf : Mono f) : Mono (F.map f) := by
  have := hf
  infer_instance

private theorem mono_comp' {C : Type*} [Category C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

/-- If `s` is a nonzero section of an invertible `P` on an integral scheme, then vanishing of
`Γ(M ⊗ P)` implies vanishing of `Γ(M)`, for `M` invertible. -/
theorem isZero_secF_of_isZero_secF_tensor [IsIntegral X] (M P : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property P]
    (s : P.sections) (hs : s.eval (op ⊤) ≠ 0)
    (h : IsZero ((secF X.ringCatSheaf ⊤).obj (M ⊗ P : X.Modules))) :
    IsZero ((secF X.ringCatSheaf ⊤).obj M) := by
  have hreg := isRegularSection_of_eval_top_ne_zero P s hs
  have hEq : (tensorLeft M).IsEquivalence :=
    SheafOfModules.tensorLeftFunctor_isEquivalence X.sheaf.obj X.ringCatSheaf.property M
  have hmono : Mono ((ρ_ M).inv ≫ M ◁ P.unitHomEquiv.symm s) :=
    mono_comp' _ _ (mono_of_isIso' _ inferInstance)
      (mono_map' (tensorLeft M) (P.unitHomEquiv.symm s) hreg)
  have := Stacks.SectionsExact.preservesFiniteLimits_secF.{u, u, u} X.ringCatSheaf (⊤ : X.Opens)
  have hp : (secF X.ringCatSheaf (⊤ : X.Opens)).PreservesMonomorphisms :=
    CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape _
  have := mono_map' (secF X.ringCatSheaf ⊤) _ hmono
  exact IsZero.of_mono ((secF X.ringCatSheaf ⊤).map ((ρ_ M).inv ≫ M ◁ P.unitHomEquiv.symm s)) h

open Stacks.SheafOfModules.Invertible in
/-- Vanishing of `Γ(L^{m})` for all `m ≤ n₀` propagates to all `m ≤ n₀ + i * c` along multiplication
by a nonzero section of `L^{-c}`. -/
theorem isZero_secF_tensorPowerModule'_of_le [IsIntegral X]
    (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (j : ℤ) (s : (tensorPowerModule' L j).sections) (hs : s.eval (op ⊤) ≠ 0)
    (n₀ : ℤ) (hn₀ : ∀ m : ℤ, m ≤ n₀ → IsZero ((secF X.ringCatSheaf ⊤).obj (tensorPowerModule' L m)))
    (i : ℕ) (m : ℤ) (hm : m ≤ n₀ + i * (-j)) :
    IsZero ((secF X.ringCatSheaf ⊤).obj (tensorPowerModule' L m)) := by
  induction i generalizing m with
  | zero => exact hn₀ m (by simpa using hm)
  | succ i ih =>
    haveI := Stacks.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible
      X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L
    have h1 := ih (m + j) (by push_cast at hm; linarith)
    refine isZero_secF_of_isZero_secF_tensor (tensorPowerModule' L m) (tensorPowerModule' L j)
      s hs ?_
    exact h1.of_iso ((secF X.ringCatSheaf ⊤).mapIso
      (Stacks.SheafOfModules.TensorPower.tensorPowerMulIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L m j))

open Stacks.SheafOfModules.Invertible in
/-- **Negative twists of an ample line bundle have no sections** (`X` integral, proper over a
field, of dimension `≥ 1`): `Γ(X, L^{j}) = 0` for `j ≤ -1`.  (Stacks 0FD7 gives this for `j ≪ 0`;
for a nonzero `u ∈ Γ(L^j)` multiplication by `u` is injective on sections.) -/
theorem isZero_secF_tensorPowerModule'_of_neg [IsIntegral X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : 1 ≤ topologicalKrullDim X)
    (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [inst : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hL : Stacks.Ample.IsAmple X L) (j : ℤ) (hj : j ≤ -1) :
    IsZero ((secF X.ringCatSheaf ⊤).obj (tensorPowerModule' L j)) := by
  let : Stacks.Ample.IsInvertibleModule X L := inst
  have : (Stacks.Ample.unitModule X).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  have hassoc : ∀ x : X, IsClosed ({x} : Set X) →
      x ∉ Stacks.Divisors.associatedPoints (Stacks.Ample.unitModule X) := fun x hx => by
    obtain ⟨t, ht, ht0⟩ := exists_ne_zero_mem_maximalIdeal_stalk hdim x hx
    refine Stacks.AmpleSectionConnected.notMem_associatedPoints_unit_of_one_le_depth X x ?_
    exact Module.one_le_depth_of_isSMulRegular _ t ht (fun a b h => mul_left_cancel₀ ht0 h)
  obtain ⟨n₀, hn₀⟩ :=
    Stacks.EnriquesSeveriZariski.exists_forall_le_isZero_cohomologyOverField_zero_twistedGradedModuleTwist
      L k f hL (Stacks.Ample.unitModule X) hassoc
  have hn₀' : ∀ m : ℤ, m ≤ n₀ →
      IsZero ((secF X.ringCatSheaf ⊤).obj (tensorPowerModule' L m)) := fun m hm =>
    (Stacks.AmpleSectionConnected.isZero_secF_of_isZero_hgroup_zero X ⊤ _
      ((isZero_cohomologyOverField_iff_isZero_hgroup k f _ 0).1 (hn₀ m hm))).of_iso
      (((secF X.ringCatSheaf ⊤).mapIso (Stacks.AmpleSectionConnected.twistedGradedUnitIso X L m)).symm)
  by_cases hs : ∀ s : (tensorPowerModule' L j).sections, s.eval (op ⊤) = 0
  · refine AddCommGrpCat.isZero_iff_subsingleton.mpr ?_
    refine ⟨fun a b => ?_⟩
    have h : ∀ c : Γ(tensorPowerModule' L j, ⊤), c = 0 := fun c => by
      have := hs ((Stacks.AmpleSectionConnected.sectionsEquivEvalTop X _).symm c)
      rw [← (Stacks.AmpleSectionConnected.sectionsEquivEvalTop X _).apply_symm_apply c]
      exact this
    rw [h a, h b]
  · push Not at hs
    obtain ⟨s, hs⟩ := hs
    exact isZero_secF_tensorPowerModule'_of_le L j s hs n₀ hn₀' (1 - n₀).toNat j (by
      have h1 := Int.self_le_toNat (1 - n₀)
      nlinarith)

/-- **Negative twists of an ample line bundle have no sections** (`X` integral, proper over a
field, of dimension `≥ 1`), in the `Stacks.Ample.tensorPowModule` spelling. -/
theorem sections_negTwist_eq_zero [IsIntegral X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : 1 ≤ topologicalKrullDim X)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (j : ℤ) (hj : j ≤ -1)
    (u : Γ(Stacks.Ample.tensorPowModule X L j, ⊤)) : u = 0 := by
  have h := isZero_secF_tensorPowerModule'_of_neg f hdim L hL j hj
  have h' : IsZero ((secF X.ringCatSheaf ⊤).obj (Stacks.Ample.tensorPowModule X L j)) :=
    h.of_iso ((secF X.ringCatSheaf ⊤).mapIso
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso X L j)).symm
  have hs : Subsingleton Γ(Stacks.Ample.tensorPowModule X L j, ⊤) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 h'
  exact Subsingleton.elim _ _

end KLOS.Ji.NegTwist
