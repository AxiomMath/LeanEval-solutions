module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# Proof of `dim_inter_zeroLocus_ge`

The dimension of `D ∩ Z(s)` for `D` a closed irreducible subset of dimension `d ≥ 1` of a proper
`k`-scheme and `s` a section of an ample invertible module is at least `d - 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Tuple.Proved

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- If `D ∩ Z(s) = ∅` for `D` closed in a proper `k`-scheme and `s` a section of an ample
invertible module, then `D` is discrete, so of dimension `≤ 0`. -/
theorem topologicalKrullDim_le_zero_of_inter_empty [IsProper f] {L' : X.Modules}
    [IsInvertibleModule X L'] (hL : Scheme.Modules.IsAmple X L') (D : X.IdealSheafData)
    (s : Γ(L', ⊤)) (h : ∀ z ∈ D.support, z ∉ (Stacks.Divisors.zeroScheme X L' s).support) :
    topologicalKrullDim (D.support : Set X) ≤ 0 := by
  have hL' : Stacks.Ample.IsAmple X L' := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L').1 hL
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    L' hL' (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) s
  set ι := D.subschemeι
  have htop : ι ⁻¹ᵁ Stacks.NonvanishingOpen.nonvanishingOpen X L' s = ⊤ := by
    refine top_le_iff.mp fun y _ =>
      Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme L' s (h _ ?_)
    show ι y ∈ (D.support : Set X)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  have : IsAffine (⊤ : D.subscheme.Opens).toScheme :=
    (htop ▸ haff.preimage ι : IsAffineOpen (⊤ : D.subscheme.Opens))
  have : IsAffine D.subscheme := IsAffine.of_isIso D.subscheme.topIso.inv
  have : IsFinite (ι ≫ f) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := ι ≫ f)).2 ⟨inferInstance, inferInstance⟩
  have : DiscreteTopology D.subscheme :=
    AlgebraicGeometry.discreteTopology_of_isFinite_over_field k (ι ≫ f)
  have h0 := topologicalKrullDim_zero_of_discreteTopology D.subscheme
  rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι,
    Scheme.IdealSheafData.range_subschemeι] at h0
  exact h0

/-- The reduced closed subscheme on a closed irreducible set is integral
(cf. `KLOS.Link.LP.redSub_isIntegral`). -/
theorem isIntegral_subscheme_vanishingIdeal {Z : Set X} (hZ : IsClosed Z) (hZi : IsIrreducible Z) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩).subscheme := by
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩).subscheme :=
    Stacks.Chow.irreducibleSpace_subscheme_of_isIrreducible _ (by
      simp [Scheme.IdealSheafData.coe_support_vanishingIdeal, hZ.closure_eq, hZi])
  have : IsReduced (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZ⟩).subscheme := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem dim_inter_zeroLocus_ge [IsProper f] {L' : X.Modules} [IsInvertibleModule X L']
    (hL : Scheme.Modules.IsAmple X L') (D : X.IdealSheafData)
    (hD : IsIrreducible (D.support : Set X)) (d : ℕ) (hd : 1 ≤ d)
    (hdim : topologicalKrullDim (D.support : Set X) = (d : WithBot ℕ∞))
    (s : Γ(L', ⊤)) :
    (((d - 1 : ℕ)) : WithBot ℕ∞) ≤
      topologicalKrullDim ((D.support : Set X) ∩ zeroLocus L' s : Set X) := by
  set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    (⟨D.support, D.support.isClosed⟩ : TopologicalSpace.Closeds X) with hI
  have hIsupp : (I.support : Set X) = D.support := by
    rw [hI, Scheme.IdealSheafData.coe_support_vanishingIdeal]; simp
  have hrange : Set.range I.subschemeι = (D.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hIsupp]
  have := isIntegral_subscheme_vanishingIdeal D.support.isClosed hD
  set ι := I.subschemeι with hι
  have hYdim : topologicalKrullDim I.subscheme = (d : WithBot ℕ∞) := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι]
    rw [show Set.range ι.base = (D.support : Set X) from hrange]
    exact hdim
  by_cases hs : pullbackGlobalSections ι L' s = 0
  · obtain ⟨g, hg⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L' s ι).1 hs
    have hsub : (D.support : Set X) ⊆ zeroLocus L' s := by
      rw [← hrange]
      rintro _ ⟨y, rfl⟩
      rw [← hg]
      show _ ∈ ((Stacks.Divisors.zeroScheme X L' s).support : Set X)
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨g y, rfl⟩
    rw [Set.inter_eq_left.2 hsub, hdim]
    exact_mod_cast Nat.sub_le d 1
  · have hne : ∃ z ∈ D.support, z ∈ (Stacks.Divisors.zeroScheme X L' s).support := by
      by_contra hcon
      push Not at hcon
      have h0 := topologicalKrullDim_le_zero_of_inter_empty f hL D s hcon
      rw [hdim] at h0
      have h1 : (1 : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast hd
      have h2 : (1 : WithBot ℕ∞) ≤ 0 := h1.trans h0
      exact absurd h2 (by norm_num)
    set Z' := Stacks.Divisors.zeroScheme I.subscheme ((Scheme.Modules.pullback ι).obj L')
      (pullbackGlobalSections ι L' s) with hZ'
    have hcomap : Z' = (Stacks.Divisors.zeroScheme X L' s).comap ι :=
      Stacks.Divisors.zeroScheme_pullback ι L' s
    have hne' : Nonempty Z'.subscheme := by
      obtain ⟨z, hz, hz'⟩ := hne
      obtain ⟨y, rfl⟩ : z ∈ Set.range ι := by rw [hrange]; exact hz
      have : y ∈ (Z'.support : Set I.subscheme) := by
        rw [hcomap, Scheme.IdealSheafData.support_comap]
        exact hz'
      rw [← Scheme.IdealSheafData.range_subschemeι] at this
      obtain ⟨w, -⟩ := this
      exact ⟨w⟩
    have hdimZ : topologicalKrullDim Z'.subscheme = ((d - 1 : ℕ) : WithBot ℕ∞) :=
      Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (f := ι ≫ f) _ _ hs
        (d := d - 1) (by rw [hYdim, Nat.sub_add_cancel hd])
    have hrange2 : Set.range (Z'.subschemeι ≫ ι).base =
        (D.support : Set X) ∩ zeroLocus L' s := by
      have h1 : Set.range Z'.subschemeι.base = ι ⁻¹' ((Stacks.Divisors.zeroScheme X L' s).support : Set X) := by
        rw [show Set.range Z'.subschemeι.base = (Z'.support : Set I.subscheme) from
          Z'.range_subschemeι, hcomap, Scheme.IdealSheafData.support_comap]
        rfl
      have h2 : Set.range (Z'.subschemeι ≫ ι).base = ι.base '' Set.range Z'.subschemeι.base := by
        rw [← Set.range_comp]; rfl
      rw [h2]
      rw [h1, Set.image_preimage_eq_inter_range, Set.inter_comm]
      show _ ∩ _ = _
      rw [show Set.range ι.base = (D.support : Set X) from hrange]
      rfl
    rw [← hrange2, ← Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion, hdimZ]

end KLOS.Bertini.Tuple.Proved

end
