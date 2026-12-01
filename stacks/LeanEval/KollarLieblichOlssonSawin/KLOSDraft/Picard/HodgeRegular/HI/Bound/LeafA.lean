module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafABridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ZeroIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobCore
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import StacksFrontier.AlgebraicGeometry.Curves.GeometricallyReducedCohenMacaulay
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaf (a): `exists_integral_zeroScheme`

Bertini (book 10.1.16) applied to `A` on the regular (hence smooth, hence geometrically reduced)
surface `Y` gives, for `m ≫ 0`, a nonzero section of `A^m` with irreducible and reduced zero scheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.HI.LeafA

variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem irreducibleSpace_of_isIrreducible_range {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (f : X → Z) (hf : Topology.IsEmbedding f)
    (h : IsIrreducible (Set.range f)) : IrreducibleSpace X := by
  haveI : IrreducibleSpace (Set.range f) := Subtype.irreducibleSpace h
  exact Function.Surjective.irreducibleSpace hf.toHomeomorph.symm.continuous
    hf.toHomeomorph.symm.surjective

theorem isEmpty_subscheme_of_support_eq_empty (W : Y.IdealSheafData) (h : (W.support : Set Y) = ∅) :
    IsEmpty W.subscheme := by
  refine ⟨fun p => ?_⟩
  have : W.subschemeι p ∈ (W.support : Set Y) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨p, rfl⟩
  rw [h] at this
  exact this

theorem geomReduced_of_offBase_empty {g : Y ⟶ Spec (.of k)} (D W : Y.IdealSheafData)
    (hW : (W.support : Set Y) = ∅)
    (h : GeometricallyReduced (Bertini.offBaseHom g D W)) :
    GeometricallyReduced (D.subschemeι ≫ g) := by
  set U : D.subscheme.Opens := D.subschemeι ⁻¹ᵁ (W.support.compl : Y.Opens) with hU
  have hUtop : U = ⊤ := by
    ext x
    simp only [hU, Scheme.Hom.coe_preimage, Set.mem_preimage, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    show D.subschemeι x ∉ (W.support : Set Y)
    rw [hW]; exact fun h => h
  haveI : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [Scheme.Opens.opensRange_ι, hUtop])
  have heq : D.subschemeι ≫ g = inv U.ι ≫ Bertini.offBaseHom g D W := by
    simp [Bertini.offBaseHom]
  rw [heq]
  exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
    (inv U.ι) _ h.geometrically_isReduced⟩


/-- Core statement on `tensorPowModule`: for some `m > 0` a nonzero section of `A^m` has
integral zero scheme. -/
theorem exists_integral_tensorPow [CharZero k] {g : Y ⟶ Spec (.of k)} [IsProper g] [IsIntegral Y]
    [IsNoetherian Y] (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A : Y.Modules)
    [IsInvertibleModule Y A] (hA : Scheme.Modules.IsAmple Y A) :
    ∃ (m : ℕ) (_ : 0 < m) (s : Γ(tensorPowModule Y A (m : ℤ), ⊤)), s ≠ 0 ∧
      IsIntegral (zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) s).subscheme := by
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  haveI : LocallyOfFiniteType g := inferInstance
  haveI : IsLocallyNoetherian Y := inferInstance
  haveI : Smooth g := smooth_of_isRegular_over_perfectField g hreg
  haveI : GeometricallyReduced g := geometricallyReduced_of_smooth g
  set W : Y.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure (∅ : Set Y), isClosed_closure⟩ with hW
  have hWe : (W.support : Set Y) = ∅ := by
    rw [hW, Scheme.IdealSheafData.coe_support_vanishingIdeal]; simp
  haveI := isEmpty_subscheme_of_support_eq_empty W hWe
  haveI : IsIso (⊥ : Y.IdealSheafData).subschemeι := inferInstance
  have hGR : ∀ i : Fin 1, GeometricallyReduced
      (((fun _ : Fin 1 => (⊥ : Y.IdealSheafData)) i).subschemeι ≫ g) := fun i =>
    ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced)
      (asIso (⊥ : Y.IdealSheafData).subschemeι).hom g
      (‹GeometricallyReduced g›).geometrically_isReduced⟩
  have hZint : ∀ i : Fin 1, IsIntegral ((fun _ : Fin 1 => (⊥ : Y.IdealSheafData)) i).subscheme :=
    fun i => by
      haveI : IsOpenImmersion (⊥ : Y.IdealSheafData).subschemeι := inferInstance
      haveI : Nonempty (⊥ : Y.IdealSheafData).subscheme :=
        ⟨(inv (⊥ : Y.IdealSheafData).subschemeι).base (Classical.arbitrary Y)⟩
      exact isIntegral_of_isOpenImmersion (⊥ : Y.IdealSheafData).subschemeι
  have hZdim : ∀ i : Fin 1, (2 : WithBot ℕ∞) ≤
      topologicalKrullDim ((fun _ : Fin 1 => (⊥ : Y.IdealSheafData)) i).subscheme := fun i => by
    dsimp only
    rw [KLOS.topologicalKrullDim_eq_of_homeomorph
      (asIso (⊥ : Y.IdealSheafData).subschemeι).schemeIsoToHomeo, hdim]
  have hZW : ∀ i : Fin 1, ¬ (((fun _ : Fin 1 => (⊥ : Y.IdealSheafData)) i).support : Set Y) ⊆
      W.support := fun i h => by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    have : y ∈ ((⊥ : Y.IdealSheafData).support : Set Y) := by simp
    have := h this
    rw [hWe] at this
    exact this
  have hAs : Scheme.Modules.IsAmple Y A := hA
  obtain ⟨a, ha⟩ := Bertini.bertini_16 g hAs W (fun _ : Fin 1 => (⊥ : Y.IdealSheafData))
    hZint hZdim hZW hGR
  obtain ⟨c, hc⟩ := exists_bound_generatesOffSupport_and_isImmersion k g W
    ((Stacks.AmpleBridge.isAmple_iff_isAmple Y A).2 hAs)
  obtain ⟨m, hm0, hma, hmc⟩ : ∃ m : ℕ, 0 < m ∧ a ≤ (m : ℤ) ∧ c ≤ (m : ℤ) :=
    ⟨max (max a.toNat c.toNat) 1, by omega, by omega, by omega⟩
  refine ⟨m, hm0, ?_⟩
  obtain ⟨hgen, -⟩ := hc (m : ℤ) hmc
  haveI : (tensorPowModule Y A (m : ℤ)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y _
  haveI hfd : FiniteDimensional k (Stacks.Bertini.globalSections k g
      (tensorPowModule Y A (m : ℤ))) := KLOS.FreshPair.finiteDimensional_sections _
  have hVtop : ∀ s : Stacks.Bertini.globalSections k g (tensorPowModule Y A (m : ℤ)),
      s ∈ vanishingSections k g W A (m : ℤ) := by
    intro s
    rw [mem_vanishingSections_iff]
    haveI : Subsingleton Γ(W.subscheme, ⊤) := inferInstance
    haveI := Module.subsingleton Γ(W.subscheme, ⊤)
      Γ((Scheme.Modules.pullback W.subschemeι).obj (tensorPowModule Y A (m : ℤ)), ⊤)
    exact Subsingleton.elim _ _
  haveI : FiniteDimensional k (vanishingSections k g W A (m : ℤ)) := inferInstance
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨t, ht⟩ := Bertini.Step.exists_sec_notMem_zeroLocus W (m : ℤ) hgen y
    (by
      have : y ∉ (W.support : Set Y) := by rw [hWe]; exact id
      exact this)
  have ht0 : t ≠ 0 := by
    intro h0
    apply ht
    have h00 : Bertini.sec t = 0 := by rw [h0]; rfl
    haveI := Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule (tensorPowModule Y A (m : ℤ))
    show y ∈ ((zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec t)).support : Set Y)
    rw [h00, zeroSchemeOfSection_eq_zeroScheme]
    rw [Stacks.Divisors.zeroScheme_zero_eq_bot]
    simp
  haveI : Nontrivial (vanishingSections k g W A (m : ℤ)) := ⟨t, 0, ht0⟩
  obtain ⟨s, ⟨hirr, hgr⟩, hs0⟩ := ((ha (m : ℤ) hma).and
    (KLOS.FreshPair.isGeneral_ne_zero (k := k))).exists
  refine ⟨Bertini.sec s, fun h => hs0 (Subtype.ext h), ?_⟩
  have hirr0 : IsIrreducible (Bertini.zeroLocus (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)) := by
    have := hirr 0
    simpa [hWe] using this
  have hred : GeometricallyReduced
      ((zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)).subschemeι ≫ g) := by
    have := hgr 0
    rw [bot_sup_eq] at this
    exact geomReduced_of_offBase_empty _ W hWe this
  haveI : IsReduced (zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)).subscheme :=
    (haveI := hred; isReduced_of_geometricallyReduced
      ((zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)).subschemeι ≫ g))
  haveI : IrreducibleSpace
      (zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)).subscheme :=
    irreducibleSpace_of_isIrreducible_range _
      (zeroSchemeOfSection Y (tensorPowModule Y A (m : ℤ)) (Bertini.sec s)).subschemeι.isClosedEmbedding.isEmbedding
      (by rw [Scheme.IdealSheafData.range_subschemeι]; exact hirr0)
  exact isIntegral_of_irreducibleSpace_of_isReduced _


theorem exists_integral_zeroScheme_proved [CharZero k] {g : Y ⟶ Spec (.of k)} [IsProper g]
    [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple Y A) :
    ∃ (m : ℕ) (_ : 0 < m) (s : Γ(tw A m, ⊤)), s ≠ 0 ∧ IsIntegral (zeroSub (tw A m) s) := by
  haveI : IsInvertibleModule Y A := ‹_›
  obtain ⟨m, hm, s, hs0, hint⟩ := exists_integral_tensorPow (g := g) hreg hdim A hA
  have hcomp : (twIso A (m : ℤ)).hom.app ⊤ ((twIso A (m : ℤ)).inv.app ⊤ s) = s := by
    rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    simp [Scheme.Modules.Hom.id_app]
  refine ⟨m, hm, (twIso A (m : ℤ)).inv.app ⊤ s, ?_, ?_⟩
  · intro h
    apply hs0
    rw [← hcomp, h]
    simp
  · have heq := KLOS.FreshPair.zeroSchemeOfSection_iso (twIso A (m : ℤ))
      ((twIso A (m : ℤ)).inv.app ⊤ s)
    rw [hcomp] at heq
    show IsIntegral (Stacks.Divisors.zeroScheme Y (tw A m) _).subscheme
    rw [← zeroSchemeOfSection_eq_zeroScheme, ← heq]
    exact hint

end KLOS.HI.LeafA

end
