module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.Restrict
public import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Sum
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.DegreePositiveSection
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

set_option maxSynthPendingDepth 3

/-!
# Charts on a proper integral curve

For a proper integral `k`-scheme `Y` of dimension one with invertible sheaf `N` and nonzero global
section `e`, we build a finite-type `k`-domain `B` of transcendence degree one with
`σ : Spec B → Y` (cofinite image) and a `k`-linear map `φ` from global sections to `B` such that
the zero locus of a section corresponds to the primes containing its image. This is part of the
curve-generation step in the scheme-level-equivalence part of the KLOS linkage chain.

## Main results
* `KLOS.Link.SLE.Gen.bridge_open` : the nonvanishing locus of a section of an invertible sheaf is
  open.
* `KLOS.Link.SLE.Gen.chartMap` : the structure map `k → Γ(Y, U)`.
* `KLOS.Link.SLE.Gen.exists_phi` : the linear map `φ` on an open where `e` does not vanish.
* `KLOS.Link.SLE.Gen.exists_chart_aux` : existence of the chart `(B, σ, φ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE.Gen

open KLOS.Link.Lift

variable {k : Type u} [Field k]

theorem bridge_open {Y : Scheme.{u}} (N : Y.Modules) [IsInvertibleModule Y N] (s : Γ(N, ⊤)) :
    IsOpen (Stacks.Ample.nonvanishingLocus N s) := by
  haveI : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  rw [← AlgebraicGeometry.nonvanishingLocus_sectionsOfTop_eq]
  exact Stacks.SheafOfModules.isOpen_nonvanishingLocus (X := Y.toRingedSpace) N _

/-- The structure map `k → Γ(Y, U)`. -/
def chartMap {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (U : Y.Opens) : CommRingCat.of k ⟶ Γ(Y, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ U (by simp)

theorem finiteType_chartMap {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {U : Y.Opens} (hU : IsAffineOpen U) : (chartMap g U).hom.FiniteType := by
  unfold chartMap
  rw [CommRingCat.hom_comp]
  exact (LocallyOfFiniteType.finiteType_appLE g (isAffineOpen_top _) hU (by simp)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective)

theorem chartMap_apply {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (U : Y.Opens) (c : k) :
    (chartMap g U).hom c =
      (Y.presheaf.map (homOfLE le_top).op).hom (Stacks.Bertini.baseRingHom k g c) := rfl

section
open Stacks.SheafOfModules.TensorStalkRingedSpace
variable {Y : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property M]

theorem resT_add (T : TopologicalSpace.Opens Y.carrier) (a b : M.val.obj (op ⊤)) :
    (Stacks.SheafOfModules.sectionsOfTop M (a + b)).eval (op T) =
      (Stacks.SheafOfModules.sectionsOfTop M a).eval (op T) +
      (Stacks.SheafOfModules.sectionsOfTop M b).eval (op T) :=
  Stacks.SheafOfModules.eval_sectionsOfTop_add _ T a b

theorem resT_smul (T : TopologicalSpace.Opens Y.carrier) (r : Y.presheaf.obj (op ⊤))
    (a : M.val.obj (op ⊤)) :
    (Stacks.SheafOfModules.sectionsOfTop M (r • a)).eval (op T) =
      (Y.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op).hom r •
        (Stacks.SheafOfModules.sectionsOfTop M a).eval (op T) :=
  PresheafOfModules.map_smul M.val (homOfLE (le_top : T ≤ ⊤)).op r a

theorem bij_smul (w : M.val.obj (op ⊤)) (T : TopologicalSpace.Opens Y.carrier)
    (hT : (T : Set Y) ⊆ Stacks.SheafOfModules.nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M w)) :
    Function.Bijective fun c : Y.presheaf.obj (op T) =>
      c • (Stacks.SheafOfModules.sectionsOfTop M w).eval (op T) :=
  Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen M
    (Stacks.SheafOfModules.sectionsOfTop M w) T hT


theorem mem_basicOpen_iff (w u : M.val.obj (op ⊤)) (T : TopologicalSpace.Opens Y.carrier)
    (hT : (T : Set Y) ⊆ Stacks.SheafOfModules.nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M w))
    (h : Y.presheaf.obj (op T))
    (hh : h • (Stacks.SheafOfModules.sectionsOfTop M w).eval (op T) =
      (Stacks.SheafOfModules.sectionsOfTop M u).eval (op T)) {x : Y} (hx : x ∈ T) :
    x ∈ Y.basicOpen h ↔ x ∈ Stacks.SheafOfModules.nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M u) :=
  AlgebraicGeometry.Scheme.Modules.mem_basicOpen_iff_of_smul_eq M T u w hT h hh hx

end

/-- The `k`-algebra structure on the sections over an open. -/
@[reducible] def chartAlgebra {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (T : Y.Opens) : Algebra k Γ(Y, T) :=
  (chartMap g T).hom.toAlgebra

section
variable {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (N : Y.Modules) [IsInvertibleModule Y N]

theorem exists_phi (e : Stacks.Bertini.globalSections k g N) (T : Y.Opens)
    (hT : (T : Set Y) ⊆ Stacks.Ample.nonvanishingLocus N (secA e)) :
    letI := chartAlgebra g T
    ∃ φ : Stacks.Bertini.globalSections k g N →ₗ[k] Γ(Y, T), φ e = 1 ∧
      ∀ (s : Stacks.Bertini.globalSections k g N), ∀ x ∈ T,
        x ∈ Stacks.Ample.nonvanishingLocus N (secA s) ↔ x ∈ Y.basicOpen (φ s) := by
  letI := chartAlgebra g T
  haveI : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  let M : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace) := N
  have hbr : ∀ a : Γ(N, ⊤), Stacks.SheafOfModules.nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M a) = Stacks.Ample.nonvanishingLocus N a :=
    fun a => AlgebraicGeometry.nonvanishingLocus_sectionsOfTop_eq N a
  have hT' : (T : Set Y) ⊆ Stacks.SheafOfModules.nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M (secA e)) := by rw [hbr]; exact hT
  let ρ : Γ(N, ⊤) → M.val.obj (op T) := fun a =>
    (Stacks.SheafOfModules.sectionsOfTop M a).eval (op T)
  let Ψ := Equiv.ofBijective _ (bij_smul M (secA e) T hT')
  have hΨ : ∀ h : Γ(Y, T), Ψ h = h • ρ (secA e) := fun h => rfl
  let φf : Stacks.Bertini.globalSections k g N → Γ(Y, T) := fun s => Ψ.symm (ρ (secA s))
  have hφ : ∀ s, φf s • ρ (secA e) = ρ (secA s) := fun s => by
    rw [← hΨ]; exact Ψ.apply_symm_apply _
  have hadd : ∀ s t : Stacks.Bertini.globalSections k g N, φf (s + t) = φf s + φf t := by
    intro s t
    rw [Equiv.symm_apply_eq, hΨ, add_smul, hφ, hφ]
    exact resT_add M T (secA s) (secA t)
  have hsmul : ∀ (c : k) (s : Stacks.Bertini.globalSections k g N), φf (c • s) = c • φf s := by
    intro c s
    rw [Equiv.symm_apply_eq, hΨ, Algebra.smul_def, mul_smul, hφ]
    exact resT_smul M T (Stacks.Bertini.baseRingHom k g c) (secA s)
  refine ⟨{ toFun := φf, map_add' := hadd, map_smul' := hsmul }, ?_, ?_⟩
  · show Ψ.symm (ρ (secA e)) = 1
    rw [Equiv.symm_apply_eq, hΨ, one_smul]
  · intro s x hx
    show _ ↔ x ∈ Y.basicOpen (φf s)
    rw [mem_basicOpen_iff M (secA e) (secA s) T hT' (φf s) (hφ s) hx, hbr]

end


theorem exists_chart_aux {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsProper g]
    (hdim : topologicalKrullDim Y = 1) (N : Y.Modules) [IsInvertibleModule Y N]
    (e : Stacks.Bertini.globalSections k g N) (he : e ≠ 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
      (_ : Algebra.FiniteType k B) (σ : PrimeSpectrum B → Y)
      (φ : Stacks.Bertini.globalSections k g N →ₗ[k] B),
      Algebra.trdeg k (FractionRing B) = 1 ∧ φ e = 1 ∧ (Set.range σ)ᶜ.Finite ∧
      ∀ (s : Stacks.Bertini.globalSections k g N) (p : PrimeSpectrum B),
        σ p ∈ KLOS.Bertini.zeroLocus N (secA s) ↔ φ s ∈ p.asIdeal := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian Y := ⟨⟩
  haveI : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  have hne : (Stacks.Ample.nonvanishingLocus N (secA e)).Nonempty := by
    rw [← AlgebraicGeometry.nonvanishingLocus_sectionsOfTop_eq]
    exact AlgebraicGeometry.nonempty_nonvanishingLocus_of_ne_zero N _ he
  obtain ⟨x, hx⟩ := hne
  obtain ⟨T, hT, hxT, hTV⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⟨_, bridge_open N (secA e)⟩ : Y.Opens)) hx
  haveI : Nonempty T := ⟨⟨x, hxT⟩⟩
  obtain ⟨hfin, -⟩ := Stacks.Topology.Dimension.finite_compl_and_isClosed_singleton_of_nonempty
    hdim.le T ⟨x, hxT⟩
  letI := chartAlgebra g T
  haveI : LocallyOfFiniteType g := inferInstance
  haveI hft : Algebra.FiniteType k Γ(Y, T) := finiteType_chartMap g hT
  haveI : IsDomain Γ(Y, T) := AlgebraicGeometry.IsIntegral.component_integral T
  obtain ⟨φ, hφ1, hφ⟩ := exists_phi g N e T hTV
  refine ⟨Γ(Y, T), inferInstance, inferInstance, inferInstance, hft,
    fun p => hT.fromSpec p, φ, ?_, hφ1, ?_, ?_⟩
  · have h1 : topologicalKrullDim (T : Set Y) = 1 :=
      (topologicalKrullDim_eq_of_isOpen k Y g T T.isOpen ⟨x, hxT⟩).symm.trans hdim
    have h2 : ringKrullDim Γ(Y, T) = topologicalKrullDim (T : Set Y) := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      have e : PrimeSpectrum Γ(Y, T) ≃ₜ Set.range hT.fromSpec :=
        hT.fromSpec.isOpenEmbedding.isEmbedding.toHomeomorph
      rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph, hT.range_fromSpec]
    have hr := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, 0} k
      Γ(Y, T) (FractionRing Γ(Y, T))).1
    rw [h2, h1] at hr
    have h3 : Cardinal.toENat (Algebra.trdeg k (FractionRing Γ(Y, T))) = 1 := by
      exact_mod_cast hr.symm
    exact Cardinal.toENat_eq_one.mp h3
  · have : Set.range (fun p : PrimeSpectrum Γ(Y, T) => hT.fromSpec p) = T := hT.range_fromSpec
    rw [this]; exact hfin
  · intro s p
    have hmem : hT.fromSpec p ∈ T := hT.range_fromSpec.subset ⟨p, rfl⟩
    rw [← compl_nonvanishingLocus_eq N, Set.mem_compl_iff, hφ s _ hmem]
    show ¬ _ ↔ _
    have : hT.fromSpec p ∈ Y.basicOpen (φ s) ↔ φ s ∉ p.asIdeal := by
      change (p : Spec Γ(Y, T)) ∈ hT.fromSpec ⁻¹ᵁ Y.basicOpen (φ s) ↔ _
      rw [hT.fromSpec_preimage_basicOpen]; rfl
    rw [this, not_not]

end KLOS.Link.SLE.Gen
end
