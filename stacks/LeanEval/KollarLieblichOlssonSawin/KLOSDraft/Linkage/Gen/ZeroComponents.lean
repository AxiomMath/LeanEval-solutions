module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic

set_option maxSynthPendingDepth 3

/-!
# Irreducible components of the zero locus of a section are prime divisors
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Gen

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (M : X.Modules) [IsInvertibleModule X M]
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

/-- The zero scheme of a nonzero section, as an effective Cartier divisor. -/
theorem zeroScheme_isEffectiveCartier (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Divisors.zeroScheme X M s) := by
  have hσ : (Scheme.Modules.sectionsTopEquiv M s).eval (op ⊤) = s := by
    have := Scheme.Modules.sectionsTopEquiv_val M s (op ⊤)
    simpa using this
  have hD := Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero X M
    (Scheme.Modules.sectionsTopEquiv M s) (by rw [hσ]; exact hs)
  rwa [hσ] at hD

theorem range_zeroScheme (s : Γ(M, ⊤)) :
    Set.range (Stacks.Divisors.zeroScheme X M s).subschemeι.base = (nonvanishingLocus M s)ᶜ := by
  ext x
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp only [Set.mem_compl_iff, this, not_not]
  rfl

/-- Every irreducible component of the zero scheme has a generic point of coheight one. -/
theorem coheight_component (s : Γ(M, ⊤)) (hs : s ≠ 0)
    (ξ : (Stacks.Divisors.zeroScheme X M s).subscheme)
    (hξ : ∃ Z : irreducibleComponents (Stacks.Divisors.zeroScheme X M s).subscheme,
      IsGenericPoint ξ (Z : Set _)) :
    Order.coheight ((Stacks.Divisors.zeroScheme X M s).subschemeι.base ξ) = 1 := by
  have h := AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor _
    (zeroScheme_isEffectiveCartier M s hs) ξ hξ
  have := (ringKrullDim_stalk_eq_coheight ((Stacks.Divisors.zeroScheme X M s).subschemeι.base ξ)).symm.trans h
  exact_mod_cast this

/-- Every point of the zero locus lies in the closure of a coheight-one point of the zero locus. -/
theorem exists_coheight_one_of_mem (s : Γ(M, ⊤)) (hs : s ≠ 0) {x : X}
    (hx : x ∈ (nonvanishingLocus M s)ᶜ) :
    ∃ y : X, Order.coheight y = 1 ∧ y ∈ (nonvanishingLocus M s)ᶜ ∧ x ∈ closure {y} := by
  set D := Stacks.Divisors.zeroScheme X M s with hD
  rw [← range_zeroScheme M s] at hx
  obtain ⟨x', rfl⟩ := hx
  let C := irreducibleComponent x'
  have hCmem : C ∈ irreducibleComponents D.subscheme := irreducibleComponent_mem_irreducibleComponents x'
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  have hCirr : IsIrreducible C := isIrreducible_irreducibleComponent
  let ξ := hCirr.genericPoint
  have hξ : IsGenericPoint ξ C := by
    simpa [hCcl.closure_eq] using hCirr.isGenericPoint_genericPoint_closure
  refine ⟨D.subschemeι.base ξ, coheight_component M s hs ξ ⟨⟨C, hCmem⟩, hξ⟩, ?_, ?_⟩
  · rw [← range_zeroScheme M s]; exact ⟨ξ, rfl⟩
  · have hx' : x' ∈ closure {ξ} := by
      rw [hξ.def]; exact mem_irreducibleComponent
    simpa using map_mem_closure D.subschemeι.base.hom.continuous hx' (Set.mapsTo_image _ _)

theorem zeroLocus_eq_iUnion (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    (nonvanishingLocus M s)ᶜ =
      ⋃ y ∈ {y : X | Order.coheight y = 1 ∧ y ∈ (nonvanishingLocus M s)ᶜ}, closure {y} := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, hy1, hy2, hy3⟩ := exists_coheight_one_of_mem M s hs hx
    exact Set.mem_biUnion ⟨hy1, hy2⟩ hy3
  · refine Set.iUnion₂_subset fun y hy => ?_
    have hcl : IsClosed (nonvanishingLocus M s)ᶜ := by
      rw [← range_zeroScheme M s]
      exact (Stacks.Divisors.zeroScheme X M s).subschemeι.isClosedEmbedding.isClosed_range
    exact hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hy.2)

theorem finite_coheight_one [CompactSpace X] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    {y : X | Order.coheight y = 1 ∧ y ∈ (nonvanishingLocus M s)ᶜ}.Finite := by
  set D := Stacks.Divisors.zeroScheme X M s with hD
  haveI : CompactSpace D.subscheme := D.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  haveI : TopologicalSpace.NoetherianSpace D.subscheme := by
    haveI : IsNoetherian D.subscheme := {}
    infer_instance
  haveI : Finite (irreducibleComponents D.subscheme) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  let g : irreducibleComponents D.subscheme → X := fun C =>
    D.subschemeι.base (C.2.1.genericPoint)
  refine (Set.finite_range g).subset fun y hy => ?_
  have hy' : y ∈ Set.range D.subschemeι.base := by
    rw [range_zeroScheme M s]; exact hy.2
  obtain ⟨y', rfl⟩ := hy'
  let C := irreducibleComponent y'
  have hCmem : C ∈ irreducibleComponents D.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  have hCirr : IsIrreducible C := isIrreducible_irreducibleComponent
  have hξ : IsGenericPoint hCirr.genericPoint C := by
    simpa [hCcl.closure_eq] using hCirr.isGenericPoint_genericPoint_closure
  have hc : Order.coheight (D.subschemeι.base hCirr.genericPoint) = 1 :=
    coheight_component M s hs _ ⟨⟨C, hCmem⟩, hξ⟩
  have hx' : y' ∈ closure {hCirr.genericPoint} := by
    rw [hξ.def]; exact mem_irreducibleComponent
  have hcl : D.subschemeι.base y' ∈ closure {D.subschemeι.base hCirr.genericPoint} := by
    simpa using map_mem_closure D.subschemeι.base.hom.continuous hx' (Set.mapsTo_image _ _)
  have hle : D.subschemeι.base y' ≤ D.subschemeι.base hCirr.genericPoint :=
    (specializes_iff_mem_closure.2 hcl : _ ⤳ _)
  refine ⟨⟨C, hCmem⟩, ?_⟩
  by_contra hne
  have hlt : D.subschemeι.base y' < D.subschemeι.base hCirr.genericPoint :=
    lt_of_le_not_ge hle (fun h => hne (Specializes.antisymm h hle).eq.symm)
  have := Order.coheight_strictAnti hlt (by rw [hc]; exact ENat.coe_lt_top 1)
  rw [hy.1, hc] at this
  exact lt_irrefl _ this

end KLOS.Gen

end
