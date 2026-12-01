module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Prescribed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Topo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Sub
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Vanishing
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.TensorPower

set_option maxSynthPendingDepth 3

/-!
# The linear system `k·t₀ + ker(H⁰(L^m) → H⁰(Z₁) ⊕ H⁰(Z₂))` (leaf B of `Prescribed.lean`)

Leaf `exists_vanishing_system` is proved from the smaller leaves `finiteDimensional_sections`,
`serre_pair_surjective`, `generation_off_pair`, `imageDimGE_ker`, `zeroSet_restrictionMap`,
`zeroSetOf_smul`, `ample_section_meets`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

open Stacks.SectionsVanishingOnSubscheme (restrictionMap)

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]

/-- The reduced ideal sheaf of a closed set. -/
def redIdealS (Z : Set X) (hZ : IsClosed Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩

/-- Restriction of global sections of `M` to the two reduced closed subschemes `Z₁`, `Z₂`. -/
def pairRestr (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (M : X.Modules) :
    Stacks.Bertini.globalSections k f M →ₗ[k]
      Stacks.Bertini.globalSections k ((redIdealS Z₁ hZ₁).subschemeι ≫ f)
        ((Scheme.Modules.pullback (redIdealS Z₁ hZ₁).subschemeι).obj M) ×
      Stacks.Bertini.globalSections k ((redIdealS Z₂ hZ₂).subschemeι ≫ f)
        ((Scheme.Modules.pullback (redIdealS Z₂ hZ₂).subschemeι).obj M) :=
  (restrictionMap k f (redIdealS Z₁ hZ₁) M).prod (restrictionMap k f (redIdealS Z₂ hZ₂) M)

/-- The sections vanishing on `Z₁ ∪ Z₂`, as a linear system. -/
def kerSys (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (M : X.Modules) :
    Bertini.LinSys f M :=
  LinearMap.ker (pairRestr f Z₁ Z₂ hZ₁ hZ₂ M)

theorem range_redIdealS (Z : Set X) (hZ : IsClosed Z) :
    Set.range (redIdealS Z hZ).subschemeι = Z := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp [redIdealS]

section Leaves

variable (hX : NPVar X k f)
include hX

/-- **Leaf B1** (Stacks 02O6 for `H⁰`): global sections of a power of an invertible sheaf on an
`NPVar` form a finite dimensional `k`-space. -/
theorem finiteDimensional_sections (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X L m)) := by
  haveI := hX.isProper
  have : (tpow X L m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
    (tpow X L m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

theorem sectionsVanishingOn_le_kerSys (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (M : X.Modules) :
    Serre.sectionsVanishingOn f (Z₁ ∪ Z₂) (hZ₁.union hZ₂) M ≤ kerSys f Z₁ Z₂ hZ₁ hZ₂ M := by
  intro κ hκ
  show pairRestr f Z₁ Z₂ hZ₁ hZ₂ M κ = 0
  exact Prod.ext
    (Serre.restrictionMap_eq_zero_of_mem_sectionsVanishingOn f _ Z₁ (hZ₁.union hZ₂) hZ₁
      Set.subset_union_left _ κ hκ)
    (Serre.restrictionMap_eq_zero_of_mem_sectionsVanishingOn f _ Z₂ (hZ₁.union hZ₂) hZ₂
      Set.subset_union_right _ κ hκ)

/-- **Leaf B3** (Stacks 0FD5, generation off the support): for `m ≫ 0` the sections of `L^m`
vanishing on `Z₁ ∪ Z₂` generate `L^m` at every point outside `Z₁ ∪ Z₂`. -/
theorem generation_off_pair (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ x : X, x ∉ Z₁ → x ∉ Z₂ →
      ∃ s ∈ kerSys f Z₁ Z₂ hZ₁ hZ₂ (tpow X L m), x ∉ zeroSetOf (tpow X L m) s := by
  haveI := hX.isProper
  obtain ⟨M₀, hM₀⟩ := Serre.exists_nv_of_mem_sectionsVanishingOn f L hL (Z₁ ∪ Z₂) (hZ₁.union hZ₂)
  refine ⟨M₀, fun m hm x hx₁ hx₂ => ?_⟩
  obtain ⟨κ, hκ, hxκ⟩ := hM₀ m hm x (by rintro (h | h); exacts [hx₁ h, hx₂ h])
  refine ⟨κ, ?_, fun h => h hxκ⟩
  show pairRestr f Z₁ Z₂ hZ₁ hZ₂ (tpow X L m) κ = 0
  exact Prod.ext
    (Serre.restrictionMap_eq_zero_of_mem_sectionsVanishingOn f _ Z₁ (hZ₁.union hZ₂) hZ₁
      Set.subset_union_left _ κ hκ)
    (Serre.restrictionMap_eq_zero_of_mem_sectionsVanishingOn f _ Z₂ (hZ₁.union hZ₂) hZ₂
      Set.subset_union_right _ κ hκ)

/-- **Leaf B4** (Stacks 0FD5, immersion of `X ∖ Z` into `ℙ(V_m)`): for `m ≫ 0` the linear system of
sections vanishing on `Z₁ ∪ Z₂ ≠ X` has image of dimension `≥ 2` when `dim X ≥ 2`. -/
theorem imageDimGE_ker (hn2 : 2 ≤ topologicalKrullDim X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (hne : Z₁ ∪ Z₂ ≠ Set.univ) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → Bertini.ImageDimGE 2 (kerSys f Z₁ Z₂ hZ₁ hZ₂ (tpow X L m)) := by
  have hη : genericPoint X ∉ Z₁ ∪ Z₂ := fun h => hne (by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_minimal (by simpa using h) (hZ₁.union hZ₂))
  obtain ⟨M₀, hM₀⟩ := Serre.exists_imageDimGE_sectionsVanishingOn hX hn2 L hL (Z₁ ∪ Z₂)
    (hZ₁.union hZ₂) hη
  exact ⟨M₀, fun m hm => Serre.imageDimGE_mono
    (sectionsVanishingOn_le_kerSys f hX Z₁ Z₂ hZ₁ hZ₂ _) (hM₀ m hm)⟩

end Leaves

/-- **Leaf B5.** The zero set of the restriction of a global section to a closed subscheme is the
preimage of its zero set. -/
theorem zeroSet_restrictionMap (I : X.IdealSheafData) (M : X.Modules)
    (s : Stacks.Bertini.globalSections k f M) :
    zeroSetOf ((Scheme.Modules.pullback I.subschemeι).obj M) (restrictionMap k f I M s) =
      I.subschemeι ⁻¹' zeroSetOf M s := by
  have h := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    I.subschemeι M (s : Γ(M, ⊤))
  ext x
  have hx := Set.ext_iff.1 h x
  simp only [zeroSetOf, Set.mem_compl_iff, Set.mem_preimage]
  exact not_congr hx.symm

/-- **Leaf B6.** Scalar multiples by a nonzero `a ∈ k` do not change the zero set. -/
theorem zeroSetOf_smul {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (M : Y.Modules)
    (a : k) (ha : a ≠ 0) (s : Stacks.Bertini.globalSections k g M) :
    zeroSetOf M (a • s : Stacks.Bertini.globalSections k g M) = zeroSetOf M s := by
  let r : Γ(Y, ⊤) := Stacks.Bertini.baseRingHom k g a
  have hu : IsUnit r := (IsUnit.mk0 a ha).map (Stacks.Bertini.baseRingHom k g)
  let s' : Γ(M, ⊤) := s
  have h : (a • s : Stacks.Bertini.globalSections k g M) = r • s' := rfl
  unfold zeroSetOf
  rw [h, Stacks.Ample.nonvanishingLocus_smul]
  have : (Y.basicOpen r : Set Y) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (Y.mem_basicOpen_top r x).2 (hu.map (Y.presheaf.Γgerm x).hom)
  rw [this, Set.univ_inter]

/-- **Leaf B7.** A section of a power of an ample line bundle on an `NPVar` meets every closed
irreducible subset of dimension `≥ 1` (Stacks `AmpleSectionMeetsCurve`; positive degree). -/
theorem ample_section_meets (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (m : ℕ) (hm : 1 ≤ m) (u : Γ(tpow X L m, ⊤))
    (W : Set X) (hW : IsClosed W) (hirr : IsIrreducible W) (hdim : 1 ≤ topologicalKrullDim W) :
    (zeroSetOf (tpow X L m) u ∩ W).Nonempty := by
  by_contra hempty
  haveI := hX.isProper
  have hM : Scheme.Modules.IsAmple X (tpow X L m) :=
    (AlgebraicGeometry.isAmple_iff_tensorPower_isAmple X L m hm).1 hL
  have hM' : Stacks.Ample.IsAmple X (tpow X L m) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X (tpow X L m)).2 hM
  letI := Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule (tpow X L m)
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    (tpow X L m) hM'
    (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) u
  set T := redIdealS W hW with hT
  set ι := T.subschemeι with hι
  have hrange : Set.range ι = W := range_redIdealS W hW
  have htop : ι ⁻¹ᵁ Stacks.NonvanishingOpen.nonvanishingOpen X (tpow X L m) u = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    have hyW : ι y ∈ W := by rw [← hrange]; exact ⟨y, rfl⟩
    have hy : ι y ∉ zeroSetOf (tpow X L m) u := fun h => hempty ⟨ι y, h, hyW⟩
    have hy' : ι y ∈ Stacks.Ample.nonvanishingLocus (tpow X L m) u := by
      simpa [zeroSetOf] using hy
    have := (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      (tpow X L m) u (ι y)).1 hy'
    exact Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme (tpow X L m) u
      this
  have : IsAffine (⊤ : T.subscheme.Opens).toScheme :=
    (htop ▸ haff.preimage ι : IsAffineOpen (⊤ : T.subscheme.Opens))
  have : IsAffine T.subscheme := IsAffine.of_isIso T.subscheme.topIso.inv
  have : IsFinite (ι ≫ f) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := ι ≫ f)).2 ⟨inferInstance, inferInstance⟩
  have : DiscreteTopology T.subscheme :=
    AlgebraicGeometry.discreteTopology_of_isFinite_over_field k (ι ≫ f)
  have h0 : topologicalKrullDim T.subscheme ≤ 0 := topologicalKrullDim_zero_of_discreteTopology _
  have hemb : Topology.IsEmbedding ι := ι.isClosedEmbedding.isEmbedding
  let e : T.subscheme ≃ₜ W := (hemb.toHomeomorph).trans (Homeomorph.setCongr hrange)
  have := topologicalKrullDim_eq_of_homeomorph e
  rw [this] at h0
  exact absurd (le_trans hdim h0) (by simp)


theorem inter_eq_of_restr (Z : Set X) (hZ : IsClosed Z) (M : X.Modules)
    (a b : Stacks.Bertini.globalSections k f M) (c : k) (hc : c ≠ 0)
    (hab : restrictionMap k f (redIdealS Z hZ) M a = c • restrictionMap k f (redIdealS Z hZ) M b) :
    zeroSetOf M a ∩ Z = zeroSetOf M b ∩ Z := by
  have h1 := zeroSet_restrictionMap f (redIdealS Z hZ) M a
  have h2 := zeroSet_restrictionMap f (redIdealS Z hZ) M b
  rw [hab, zeroSetOf_smul _ _ c hc, h2] at h1
  have hr := range_redIdealS Z hZ
  ext z
  constructor
  · rintro ⟨hz, hzZ⟩
    obtain ⟨w, rfl⟩ : z ∈ Set.range (redIdealS Z hZ).subschemeι := by rw [hr]; exact hzZ
    exact ⟨(Set.ext_iff.1 h1 w).2 hz, hzZ⟩
  · rintro ⟨hz, hzZ⟩
    obtain ⟨w, rfl⟩ : z ∈ Set.range (redIdealS Z hZ).subschemeι := by rw [hr]; exact hzZ
    exact ⟨(Set.ext_iff.1 h1 w).1 hz, hzZ⟩

theorem imageDimGE_mono {M : X.Modules} {V W : Bertini.LinSys f M} (hVW : V ≤ W) {r : ℕ}
    (h : Bertini.ImageDimGE r V) : Bertini.ImageDimGE r W := by
  obtain ⟨t, ht, h1, U, hU, s, hs, g, hg, hind⟩ := h
  exact ⟨t, hVW ht, h1, U, hU, s, fun i => hVW (hs i), g, hg, hind⟩

/-- Key step for mobility: if a codimension-one point `y ∈ Z` were a zero of a section `t`
restricting to `u|_Z`, where `Z(u)` is the prime divisor `closure x`, then `Z = closure x` meets
the other subset `Zo`. -/
theorem not_mem_zeroSet_of_restr (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (m : ℕ) (hm : 1 ≤ m)
    (Z Zo : Set X) (hZ : IsClosed Z) (hZirr : IsIrreducible Z) (hZne : Z ≠ Set.univ)
    (hZo : IsClosed Zo) (hZoirr : IsIrreducible Zo) (hZodim : 1 ≤ topologicalKrullDim Zo)
    (hd : Disjoint Z Zo) (x y : CodimOne X) (u : Γ(tpow X L m, ⊤))
    (hu : zeroSetOf (tpow X L m) u = closure {x.1})
    (t : Stacks.Bertini.globalSections k f (tpow X L m))
    (hres : restrictionMap k f (redIdealS Z hZ) (tpow X L m) t =
      restrictionMap k f (redIdealS Z hZ) (tpow X L m) u)
    (hyZ : y.1 ∈ Z) : y.1 ∉ zeroSetOf (tpow X L m) t := by
  intro hyt
  haveI := hX.irreducible
  have h1 := inter_eq_of_restr f Z hZ (tpow X L m) t u 1 one_ne_zero (by rw [one_smul]; exact hres)
  have hyx : y.1 ∈ closure {x.1} := by
    rw [← hu]
    have : y.1 ∈ zeroSetOf (tpow X L m) t ∩ Z := ⟨hyt, hyZ⟩
    rw [h1] at this
    exact this.1
  have hyx' : y.1 = x.1 := eq_of_mem_closure_codimOne x.2 y.2 hyx
  have hZeq : Z = closure {y.1} := eq_closure_of_codimOne_mem hZ hZirr hZne y.2 hyZ
  obtain ⟨p, hp1, hp2⟩ := ample_section_meets f hX L hL m hm u Zo hZo hZoirr hZodim
  rw [hu, ← hyx', ← hZeq] at hp1
  exact Set.disjoint_left.1 hd hp1 hp2

theorem exists_coeff_form {G P : Type*} [AddCommGroup G] [Module k G] [AddCommGroup P]
    [Module k P] (R : G →ₗ[k] P) (t₀ : G) (τ : P) (ht₀ : R t₀ = τ)
    (hnz : τ = 0 → ∃ s ∈ LinearMap.ker R, s ≠ 0) :
    ∃ c : (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G) →ₗ[k] k,
      c ≠ 0 ∧ ∀ s : (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G),
        R s = c s • τ := by
  have ht₀V : t₀ ∈ (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G) :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self t₀)
  by_cases hτ : τ = 0
  · have hVker : (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G) ≤ LinearMap.ker R := by
      refine sup_le ?_ le_rfl
      rw [Submodule.span_singleton_le_iff_mem]
      exact LinearMap.mem_ker.2 (by rw [← hτ]; exact ht₀)
    obtain ⟨s₁, hs₁, hne⟩ := hnz hτ
    have hs₁V : s₁ ∈ (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G) :=
      Submodule.mem_sup_right hs₁
    have hs₁0 : (⟨s₁, hs₁V⟩ : (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G)) ≠ 0 :=
      fun h0 => hne (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one k hs₁0
    refine ⟨c, fun h0 => ?_, fun s => ?_⟩
    · have := hc; rw [h0] at this; simp at this
    · have : R s = 0 := LinearMap.mem_ker.1 (hVker s.2)
      rw [this, hτ, smul_zero]
  · obtain ⟨lam, hlam⟩ := Module.Projective.exists_dual_eq_one k hτ
    refine ⟨(lam ∘ₗ R) ∘ₗ (Submodule.span k {t₀} ⊔ LinearMap.ker R : Submodule k G).subtype,
      fun h0 => ?_, fun s => ?_⟩
    · have := LinearMap.congr_fun h0 ⟨t₀, ht₀V⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] at this
      rw [ht₀, hlam] at this
      exact one_ne_zero this
    · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 s.2
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hRs : R (s : G) = a • τ := by
        rw [← hyz, map_add, map_smul, ht₀, LinearMap.mem_ker.1 hz, add_zero]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hRs, map_smul, hlam,
        smul_eq_mul, mul_one]

/-- **Leaf B** (Serre vanishing for `ℐ_{Z₁ ⊔ Z₂} ⊗ L^m`, `m ≫ 0`). For an ample `L` on an `NPVar`
of dimension `≥ 2`, closed irreducible disjoint `Z₁, Z₂` of dimension `≥ 1`, and `m ≫ 0`: given
sections `uᵢ ∈ H⁰(L^m)` with zero sets the prime divisors `Hᵢ = closure xᵢ`, the linear system
`V = k·t₀ + ker(H⁰(L^m) → H⁰(Z₁) ⊕ H⁰(Z₂))`, where `t₀` restricts to `uᵢ|_{Zᵢ}`, is finite
dimensional, mobile, of image dimension `≥ 2`; the linear form `c` is the coefficient of `t₀` (so
`c s ≠ 0` implies `Z(s) ∩ Zᵢ = Hᵢ ∩ Zᵢ`).

(Primality of `Hᵢ` is needed for mobility: a codimension-one point `y` in the base locus of `V`
forces `Zᵢ = closure y ⊆ Hᵢ`, so `Zᵢ = Hᵢ`, which meets `Z_j` because `L` is ample — contradiction
with `Z₁ ∩ Z₂ = ∅`.) -/
theorem exists_vanishing_system (hX : NPVar X k f) (hn2 : 2 ≤ topologicalKrullDim X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (hi₁ : IsIrreducible Z₁) (hi₂ : IsIrreducible Z₂) (hd : Disjoint Z₁ Z₂)
    (hdim₁ : 1 ≤ topologicalKrullDim Z₁) (hdim₂ : 1 ≤ topologicalKrullDim Z₂)
    (x₁ x₂ : CodimOne X) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ u₁ u₂ : Γ(tpow X L m, ⊤),
      zeroSetOf (tpow X L m) u₁ = closure {x₁.1} → zeroSetOf (tpow X L m) u₂ = closure {x₂.1} →
      ∃ (V : Bertini.LinSys f (tpow X L m)) (_ : FiniteDimensional k V) (c : V →ₗ[k] k),
        c ≠ 0 ∧ Bertini.IsMobile V ∧ Bertini.ImageDimGE 2 V ∧
        (∀ s : V, c s ≠ 0 →
          zeroSetOf (tpow X L m) (Bertini.sec s) ∩ Z₁ = closure {x₁.1} ∩ Z₁ ∧
          zeroSetOf (tpow X L m) (Bertini.sec s) ∩ Z₂ = closure {x₂.1} ∩ Z₂) := by
  haveI := hX.irreducible
  haveI := hX.isProper
  have hZ₁ne : Z₁ ≠ Set.univ := by
    intro h
    obtain ⟨q, hq⟩ := hi₂.nonempty
    exact Set.disjoint_right.1 hd hq (h ▸ Set.mem_univ q)
  have hZ₂ne : Z₂ ≠ Set.univ := by
    intro h
    obtain ⟨q, hq⟩ := hi₁.nonempty
    exact Set.disjoint_left.1 hd hq (h ▸ Set.mem_univ q)
  have key : ∀ (Z Zo : Set X) (hZ : IsClosed Z) (hZirr : IsIrreducible Z) (hZne : Z ≠ Set.univ)
      (hZo : IsClosed Zo) (hZoirr : IsIrreducible Zo) (hZodim : 1 ≤ topologicalKrullDim Zo)
      (hd : Disjoint Z Zo) (x y : CodimOne X) (m : ℕ) (hm : 1 ≤ m) (u : Γ(tpow X L m, ⊤)),
      zeroSetOf (tpow X L m) u = closure {x.1} → y.1 ∉ Z ∩ closure {x.1} := by
    intro Z Zo hZ hZirr hZne hZo hZoirr hZodim hd x y m hm u hu ⟨hyZ, hyx⟩
    have hyx' : y.1 = x.1 := eq_of_mem_closure_codimOne x.2 y.2 hyx
    have hZeq : Z = closure {y.1} := eq_closure_of_codimOne_mem hZ hZirr hZne y.2 hyZ
    obtain ⟨p, hp1, hp2⟩ := ample_section_meets f hX L hL m hm u Zo hZo hZoirr hZodim
    rw [hu, ← hyx', ← hZeq] at hp1
    exact Set.disjoint_left.1 hd hp1 hp2
  obtain ⟨M, hM⟩ := Serre.exists_vanishing_system_aux (f := f) hX hn2 L hL Z₁ Z₂ hZ₁ hZ₂ hi₁ hi₂ hd
    (closure {x₁.1}) (closure {x₂.1})
    (fun m hm u₁ u₂ hu₁ hu₂ y =>
      ⟨key Z₁ Z₂ hZ₁ hi₁ hZ₁ne hZ₂ hi₂ hdim₂ hd x₁ y m hm u₁ hu₁,
       key Z₂ Z₁ hZ₂ hi₂ hZ₂ne hZ₁ hi₁ hdim₁ hd.symm x₂ y m hm u₂ hu₂⟩)
    (fun m s => Lsim.zeroLocus_eq_zeroSetOf (tpow X L m) s)
  refine ⟨M, fun m hm u₁ u₂ hu₁ hu₂ => ?_⟩
  obtain ⟨V, hfd, c, d, hc, -, hmob, himg, hcp, -⟩ := hM m hm u₁ u₂ hu₁ hu₂
  exact ⟨V, hfd, c, hc, hmob, himg, hcp⟩

end KLOS.Lsim

end
