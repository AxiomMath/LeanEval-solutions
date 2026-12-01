module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension

set_option maxSynthPendingDepth 3

/-!
# Layer A: zero sets of sections are divisor sets

The zero set of a global section of an invertible module equals the support of its zero scheme;
for a section whose zero set is not everything, the zero scheme is an effective Cartier divisor;
hence zero sets are `IsDivSet`s (see `Defs`). Also: a Noetherian scheme has Noetherian closed subschemes.

## Main results
* `KLOS.Lsim.zeroSetOf_eq_supportSet` : `zeroSetOf L s` is the support of the zero scheme of `s`.
* `KLOS.Lsim.isEffectiveCartier_zeroSchemeOfSection` : the zero scheme of a non-identically-vanishing section is effective Cartier.
* `KLOS.Lsim.isDivSet_zeroSetOf` : zero sets of sections are divisor sets.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem zeroSetOf_eq_supportSet (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤)) :
    zeroSetOf L s = (Stacks.Chow.zeroSchemeOfSection X L s).supportSet := by
  ext x
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  have := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x
  simp only [zeroSetOf, Set.mem_compl_iff, this, not_not]

variable [CompactSpace X]

open Stacks.Divisors in
theorem isEffectiveCartier_zeroSchemeOfSection (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤))
    (hs : zeroSetOf L s ≠ Set.univ) :
    IsEffectiveCartierDivisor (Stacks.Chow.zeroSchemeOfSection X L s) := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  refine isEffectiveCartierDivisor_of_isLocallyPrincipal _ ?_ (Stacks.Divisors.isLocallyPrincipal_zeroScheme _ _ _)
  intro h
  apply hs
  rw [zeroSetOf_eq_supportSet, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, h]
  ext x
  simp [Scheme.IdealSheafData.mem_supportSet_iff_mem_support, Scheme.IdealSheafData.support_bot]
  trivial

instance (priority := 10) noeth : TopologicalSpace.NoetherianSpace X := by
  haveI : IsNoetherian X := ⟨⟩
  infer_instance

theorem noeth_sub (I : X.IdealSheafData) : TopologicalSpace.NoetherianSpace I.subscheme := by
  have := I.subschemeι.isClosedEmbedding
  exact this.noetherianSpace


theorem isDivSet_zeroSetOf (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤))
    (hs : zeroSetOf L s ≠ Set.univ) : IsDivSet X (zeroSetOf L s) := by
  set I := Stacks.Chow.zeroSchemeOfSection X L s with hI
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  have hcart := isEffectiveCartier_zeroSchemeOfSection L s hs
  haveI := noeth_sub I
  have hZ : zeroSetOf L s = Set.range I.subschemeι := by
    rw [zeroSetOf_eq_supportSet, ← hI]; ext x
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact Iff.of_eq (congrArg (x ∈ ·) I.range_subschemeι.symm)
  let T : Set I.subscheme := {ξ | ∃ Z : irreducibleComponents I.subscheme, IsGenericPoint ξ (Z : Set I.subscheme)}
  have hcod : ∀ ξ ∈ T, Order.coheight (I.subschemeι ξ) = 1 := by
    intro ξ hξ
    have := AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor I hcart ξ hξ
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at this
    exact_mod_cast this
  have hTfin : T.Finite := by
    refine Set.Finite.subset (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.biUnion
      (t := fun Z : Set I.subscheme => {ξ | IsGenericPoint ξ Z}) fun Z _ =>
        Set.Subsingleton.finite fun a ha b hb => ha.eq hb) ?_
    rintro ξ ⟨Z, hZ'⟩
    exact Set.mem_iUnion₂.2 ⟨Z.1, Z.2, hZ'⟩
  have hclosed : IsClosed (Set.range I.subschemeι) := I.subschemeι.isClosedEmbedding.isClosed_range
  refine ⟨{x : CodimOne X | ∃ ξ ∈ T, I.subschemeι ξ = x.1}, ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (hTfin.image I.subschemeι).subset ?_
    rintro _ ⟨x, ⟨ξ, hξ, hx⟩, rfl⟩
    exact ⟨ξ, hξ, hx⟩
  · rw [hZ]
    ext z
    simp only [Set.mem_iUnion, exists_prop, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨ξ, hξ⟩ := QuasiSober.sober
        (isIrreducible_irreducibleComponent (x := w)) (isClosed_irreducibleComponent (x := w))
      have hT : ξ ∈ T := ⟨⟨_, irreducibleComponent_mem_irreducibleComponents w⟩, hξ⟩
      refine ⟨⟨I.subschemeι ξ, hcod ξ hT⟩, ⟨ξ, hT, rfl⟩, ?_⟩
      have : w ∈ closure {ξ} := by rw [hξ.def]; exact mem_irreducibleComponent (x := w)
      have h2 := image_closure_subset_closure_image I.subschemeι.continuous ⟨w, this, rfl⟩
      simpa [Set.image_singleton] using h2
    · rintro ⟨x, ⟨ξ, hξ, hx⟩, hz⟩
      have : closure {x.1} ⊆ Set.range I.subschemeι :=
        closure_minimal (by rw [Set.singleton_subset_iff, ← hx]; exact ⟨ξ, rfl⟩) hclosed
      exact this hz

end KLOS.Lsim
