module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceMobileWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.VanishingImage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Uniform Bertini on `X` for sections vanishing on a closed set `W`

The threshold `n₁` of `KLOS.Bertini.S16.irreducible_general_uniform` depends only on `(X, W)`, not on
the integral closed subvariety `Z`.  Hence on every closed integral `T ⊆ X` of dimension `≥ 2` not
contained in `W`, for `n ≥ n₀`, there is a section `s` of `A^n` vanishing on `W`, not vanishing
identically on `T`, with `(T ∩ Z(s)) ∖ W` irreducible.  Applied to the general surfaces
`T = ι(S_{s'})` and `W = ⋃ D_x` this gives `BertQ` uniformly in `s'` (leaf `surface_mobile_bertini`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Uniform Bertini on `X`.** For `W ⊆ X` closed there is `n₀` such that for every `n ≥ n₀` and every
closed integral `T ⊆ X` of dimension `≥ 2` not contained in `W` there is a section `s` of `A^n`
vanishing on `W` and not identically on `T`, with `(T ∩ Z(s)) ∖ W` irreducible. -/
theorem exists_bertini_vanishing (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (W : Set X) (hW : IsClosed W) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : Set X, IsClosed T → IsIrreducible T →
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim T → ¬ T ⊆ W →
      ∃ s : Γ(tpow X A n, ⊤), W ⊆ zeroSetOf (tpow X A n) s ∧ ¬ T ⊆ zeroSetOf (tpow X A n) s ∧
        IsIrreducible ((T ∩ zeroSetOf (tpow X A n) s) \ W) := by
  haveI := hX.isProper
  haveI := hX.charZero
  haveI : Infinite k := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X A :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A)
  set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨W, hW⟩ with hI
  have hsupp : (I.support : Set X) = W := Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨W, hW⟩
  have hL' : Stacks.Ample.IsAmple X A := (Stacks.AmpleBridge.isAmple_iff_isAmple X A).2 hA
  obtain ⟨n₁, hn₁⟩ := KLOS.Bertini.S16.irreducible_general_uniform f hA I
  obtain ⟨m₀, hm₀⟩ := KLOS.Gen.exists_section_vanishing_nonvanishing f I A hL'
  refine ⟨max m₀ n₁.toNat, fun n hn T hT hTi hTd hTW => ?_⟩
  have hn1 : n₁ ≤ (n : ℤ) := by
    have h1 : n₁.toNat ≤ n := le_trans (le_max_right _ _) hn
    have := Int.self_le_toNat n₁
    omega
  have hn0 : m₀ ≤ n := le_trans (le_max_left _ _) hn
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f
      (Stacks.Ample.tensorPowModule X A (n : ℤ))) :=
    Serre.finiteDimensional_globalSections_invertible f _
  haveI : FiniteDimensional k
      (Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I A (n : ℤ)) := inferInstance
  set Z : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨T, hT⟩ with hZ
  have hZi : IsIntegral Z.subscheme := Bertini.Tuple.Proved.isIntegral_subscheme_vanishingIdeal hT hTi
  have hZs : (Z.support : Set X) = T := Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨T, hT⟩
  have hZd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion Z.subschemeι]
    have : Set.range Z.subschemeι.base = T := by
      show Set.range Z.subschemeι.base = T
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hZs
    rw [this]; exact hTd
  have hZW : ¬ (Z.support : Set X) ⊆ I.support := by rw [hZs, hsupp]; exact hTW
  have hgen := hn₁ n hn1 Z hZi hZd hZW
  obtain ⟨x, hxT, hxW⟩ := Set.not_subset.1 hTW
  obtain ⟨t, ht0, htx⟩ := hm₀ n hn0 x (by rw [← SetLike.mem_coe, hsupp]; exact hxW)
  let t' : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I A (n : ℤ) :=
    ⟨(t : Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X A (n : ℤ))),
      (Stacks.SectionsVanishingOnSubscheme.mem_vanishingSections_iff k f I A (n : ℤ) _).2 ht0⟩
  have hxt : x ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A (n : ℤ))
      (KLOS.Bertini.sec t') := by
    rw [KLOS.Gen.zeroLocus_eq_zeroSetOf']
    exact fun h => h htx
  have hgen2 := KLOS.GProofs.IrredLift.isGeneral_notMem_zeroLocus (f := f)
    (Stacks.Ample.tensorPowModule X A (n : ℤ))
    (Stacks.SectionsVanishingOnSubscheme.vanishingSections k f I A (n : ℤ)) t' x hxt
  obtain ⟨s, hs1, hs2⟩ := (hgen.and hgen2).exists
  have hsV := s.2
  have hs0 : pullbackGlobalSections I.subschemeι (Stacks.Ample.tensorPowModule X A (n : ℤ))
      (KLOS.Bertini.sec s) = 0 :=
    (Stacks.SectionsVanishingOnSubscheme.mem_vanishingSections_iff k f I A (n : ℤ) _).1 hsV
  let e := KLOS.Gen.tpowIso A n
  have hnv : Stacks.Ample.nonvanishingLocus (tpow X A n) (e.inv.app ⊤ (KLOS.Bertini.sec s)) =
      Stacks.Ample.nonvanishingLocus _ (KLOS.Bertini.sec s) :=
    Stacks.Ample.nonvanishingLocus_congr e.symm _
  have hzs : zeroSetOf (tpow X A n) (e.inv.app ⊤ (KLOS.Bertini.sec s)) =
      zeroSetOf (Stacks.Ample.tensorPowModule X A (n : ℤ)) (KLOS.Bertini.sec s) := by
    simp only [zeroSetOf, hnv]
  refine ⟨e.inv.app ⊤ (KLOS.Bertini.sec s), ?_, ?_, ?_⟩
  · rw [hzs, ← hsupp, ← Scheme.IdealSheafData.range_subschemeι]
    rintro _ ⟨y, rfl⟩ hnz
    have h1 : y ∈ I.subschemeι.base ⁻¹' Stacks.Ample.nonvanishingLocus
        (Stacks.Ample.tensorPowModule X A (n : ℤ)) (KLOS.Bertini.sec s) := hnz
    rw [Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections] at h1
    rw [show pullbackGlobalSections I.subschemeι (Stacks.Ample.tensorPowModule X A (n : ℤ))
      (KLOS.Bertini.sec s) = 0 from hs0] at h1
    have : y ∈ Stacks.Ample.nonvanishingLocus _ (0 : Γ((Scheme.Modules.pullback I.subschemeι).obj
        (Stacks.Ample.tensorPowModule X A (n : ℤ)), ⊤)) := h1
    simp at this
  · rw [hzs]
    intro hsub
    have := hsub hxT
    rw [← KLOS.Gen.zeroLocus_eq_zeroSetOf'] at this
    exact hs2 this
  · rw [hzs]
    have := hs1
    rw [hZs, hsupp, KLOS.Gen.zeroLocus_eq_zeroSetOf'] at this
    exact this

theorem isIrreducible_of_image_inducing {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {g : Y → Z} (hg : Topology.IsInducing g) {E : Set Y} (hE : IsIrreducible (g '' E)) :
    IsIrreducible E := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, a, ha, _⟩ := hE.nonempty
    exact ⟨a, ha⟩
  · intro u v hu hv ⟨a, haE, hau⟩ ⟨b, hbE, hbv⟩
    obtain ⟨u', hu', rfl⟩ := hg.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := hg.isOpen_iff.1 hv
    obtain ⟨_, ⟨c, hcE, rfl⟩, hz⟩ := hE.2 u' v' hu' hv' ⟨g a, ⟨a, haE, rfl⟩, hau⟩
      ⟨g b, ⟨b, hbE, rfl⟩, hbv⟩
    exact ⟨c, hcE, hz⟩

section Surf

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
  [IsClosedImmersion ι]

/-- A good surface is not contained in `⋃_{x ∈ xs} D_x`. -/
theorem not_range_subset_union (xs : Finset (CodimOne X))
    (hcurve : ∀ x ∈ xs, ∃ w : CodimOne Zs, ι '' closure {w.1} = closure {x.1} ∩ Set.range ι) :
    ¬ Set.range ι ⊆ ⋃ x ∈ xs, closure ({x.1} : Set X) := by
  classical
  intro h
  have hirr : IsIrreducible (Set.range ι) := by simpa using (IrreducibleSpace.isIrreducible_univ Zs).image ι ι.continuous.continuousOn
  obtain ⟨z, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr
    (xs.image fun x : CodimOne X => closure ({x.1} : Set X))
    (by simp only [Finset.mem_image]; rintro _ ⟨x, -, rfl⟩; exact isClosed_closure)
    (by
      intro y hy
      have := h hy
      simp only [Set.mem_iUnion] at this
      obtain ⟨x, hx, hy⟩ := this
      exact ⟨closure {x.1}, by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩, hy⟩)
  simp only [Finset.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨w, hw⟩ := hcurve x hx
  have hall : closure ({w.1} : Set Zs) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have : ι y ∈ closure ({x.1} : Set X) ∩ Set.range ι := ⟨hsub ⟨y, rfl⟩, y, rfl⟩
    rw [← hw] at this
    obtain ⟨y', hy', hyy⟩ := this
    rwa [← ι.isClosedEmbedding.injective hyy]
  have hmax : IsMax w.1 := by
    intro z _
    exact (specializes_iff_mem_closure.2 (hall ▸ Set.mem_univ z) : w.1 ⤳ z)
  have h0 := Order.coheight_eq_zero.2 hmax
  have h1 := w.2
  rw [h0] at h1
  exact absurd h1 (by simp)

/-- **Uniform `BertQ`.** There is a threshold `n₀` (depending only on `X`, `A`, `xs`) such that every
good surface `ι : Zs ⟶ X` satisfies `BertQ ι A xs m₁` for all `m₁ ≥ n₀`. -/
theorem exists_bertQ_uniform (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (xs : Finset (CodimOne X)) :
    ∃ n₀ : ℕ, ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι], GoodSurf f ι xs → ∀ m₁ : ℕ, n₀ ≤ m₁ → BertQ ι A xs m₁ := by
  classical
  have hWc : IsClosed (⋃ x ∈ xs, closure ({x.1} : Set X)) :=
    Set.Finite.isClosed_biUnion xs.finite_toSet fun _ _ => isClosed_closure
  obtain ⟨n₀, hn₀⟩ := exists_bertini_vanishing hX A hA _ hWc
  refine ⟨n₀, fun Zs _ _ ι _ hw m₁ hm => ?_⟩
  have hTc : IsClosed (Set.range ι) := ι.isClosedEmbedding.isClosed_range
  have hTi : IsIrreducible (Set.range ι) := by
    simpa using (IrreducibleSpace.isIrreducible_univ Zs).image ι ι.continuous.continuousOn
  have hTd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range ι) := by
    have := Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι
    rw [hw.dim2] at this
    exact this.le
  obtain ⟨s, hs1, hs2, hs3⟩ := hn₀ m₁ hm _ hTc hTi hTd (not_range_subset_union ι xs hw.curve)
  refine ⟨resSec ι (tpow X A m₁) s, ?_, ?_, ?_⟩
  · have : DSet ι xs = ι ⁻¹' ⋃ x ∈ xs, closure ({x.1} : Set X) := by
      simp [DSet, Set.preimage_iUnion]
    rw [zeroSetOf_resSec, this]
    exact Set.preimage_mono hs1
  · rw [zeroSetOf_resSec]
    intro h
    apply hs2
    rintro _ ⟨z, rfl⟩
    exact (Set.eq_univ_iff_forall.1 h z : z ∈ ι ⁻¹' _)
  · have hD : DSet ι xs = ι ⁻¹' ⋃ x ∈ xs, closure ({x.1} : Set X) := by
      simp [DSet, Set.preimage_iUnion]
    rw [zeroSetOf_resSec, hD, ← Set.preimage_diff]
    refine isIrreducible_of_image_inducing ι.isClosedEmbedding.isInducing ?_
    rw [Set.image_preimage_eq_inter_range]
    convert hs3 using 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_diff]
    tauto

end Surf

end KLOS.Lsim.Dense

end
