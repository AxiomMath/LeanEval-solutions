module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesChartRatio

set_option maxSynthPendingDepth 3

/-!
# Dominance of the graph map of a pencil

Part of the kernel-family construction. For sections `σ₀,…,σₘ` of an ample invertible `L` on a
proper integral `X`, with finite base locus and `dim X = m + 1`, the graph map
`baseFreeOpen σ → X × ℙᵐ` is dominant. Also: the coordinate hyperplanes `hyper i` of `ℙᵐ`, and
the description of the base locus as the common zero locus.

## Main results
* `KLOS.Ji.Fam.hyper` : the `i`-th coordinate hyperplane of `ℙᵐ_k`.
* `KLOS.Ji.Fam.isClosed_hyper` : `hyper i` is closed.
* `KLOS.Ji.Fam.mem_hyper_iff` : a point maps into `hyper i` iff it lies in the zero locus of `σ i`.
* `KLOS.Ji.Fam.topologicalKrullDim_finite_le_zero` : a finite closed subset of a Jacobson space has dimension `≤ 0`.
* `KLOS.Ji.Fam.mem_baseLocus_iff` : `x ∈ baseLocus σ` iff all `σ i` vanish at `x`.
* `KLOS.Ji.Fam.isDominant_graphMap_aux` : the graph map is dominant.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

namespace KLOS.Ji.Fam

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- The `i`-th coordinate hyperplane of `ℙᵐ_k`. -/
def hyper (i : Fin (m + 1)) : Set (projectiveSpaceOver m (Spec (.of k))) :=
  ((projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) ⁻¹ᵁ
    AlgebraicGeometry.Proj.basicOpen (Stacks.SectionsToProjectiveSpace.coordGrading.{u} m)
      (MvPolynomial.X i) : (projectiveSpaceOver m (Spec (.of k))).Opens) :
        Set (projectiveSpaceOver m (Spec (.of k))))ᶜ

theorem isClosed_hyper (i : Fin (m + 1)) : IsClosed (hyper (k := k) i) :=
  (TopologicalSpace.Opens.isOpen _).isClosed_compl

theorem mem_hyper_iff (x : (baseFreeOpen σ : Scheme.{u})) (i : Fin (m + 1)) :
    (graphMap σ f).base x ∈ (hyper i : Set (projectiveSpaceOver m (Spec (.of k)))) ↔
      (baseFreeOpen σ).ι x ∈ KLOS.Bertini.zeroLocus L (σ i) := by
  haveI := Stacks.InvertiblePullback.isInvertibleModule_pullback (baseFreeOpen σ).ι L
  have hs := generatesStalks_baseFreeOpen σ
  set s : Fin (m + 1) → Γ((Scheme.Modules.pullback (baseFreeOpen σ).ι).obj L, ⊤) :=
    fun i => AlgebraicGeometry.pullbackGlobalSections (baseFreeOpen σ).ι L (σ i) with hsdef
  have hsnd := Stacks.ProjectiveFromSections.toProjectiveSpaceOver_snd s hs ((baseFreeOpen σ).ι ≫ f)
  have h1 : (projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k))).base
      ((graphMap σ f).base x) =
      (Stacks.ProjectiveFromSections.toProjectiveSpaceAtUniverse s hs).base x := by
    rw [← hsnd]; rfl
  have h2 := Stacks.ProjectiveFromSections.preimage_basicOpen_eq_nvCover_canonical s hs i
  have h3 : (graphMap σ f).base x ∈ (hyper i : Set (projectiveSpaceOver m (Spec (.of k)))) ↔
      x ∉ Stacks.ProjectiveFromSections.nvCover s i := by
    rw [← h2]
    show _ ∉ _ ↔ _ ∉ _
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage]
    rw [h1]
  have key : x ∈ Stacks.ProjectiveFromSections.nvCover s i ↔
      (baseFreeOpen σ).ι x ∈ Stacks.Ample.nonvanishingLocus L (σ i) := by
    show x ∈ Stacks.ProjectiveFromSections.nvOpen _ _ ↔ _
    have e := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
      (baseFreeOpen σ).ι L (σ i)
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
    rw [← e]
    rfl
  rw [h3, Bertini.Jouanolou.Misc.mem_zeroLocus_iff']
  exact not_congr key

/-- A finite closed subset of a scheme locally of finite type over a field has dimension `≤ 0`
(its points are closed, as closed points are dense in the closure of any point). -/
theorem topologicalKrullDim_finite_le_zero [JacobsonSpace X] {B : Set X} (hB : IsClosed B)
    (hfin : B.Finite) : topologicalKrullDim B ≤ 0 := by
  have hcl : ∀ x ∈ B, IsClosed ({x} : Set X) := by
    intro x hx
    have hC : IsClosed (closure ({x} : Set X)) := isClosed_closure
    have h1 := JacobsonSpace.closure_inter_closedPoints hC
    have hsub : closure ({x} : Set X) ⊆ B := hB.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx)
    have hfin2 : (closure ({x} : Set X) ∩ closedPoints X).Finite := hfin.subset
      (Set.inter_subset_left.trans hsub)
    have hclo : IsClosed (closure ({x} : Set X) ∩ closedPoints X) := by
      have : closure ({x} : Set X) ∩ closedPoints X =
          ⋃ y ∈ closure ({x} : Set X) ∩ closedPoints X, ({y} : Set X) := by
        ext y; simp
      rw [this]
      exact hfin2.isClosed_biUnion fun y hy => hy.2
    rw [hclo.closure_eq] at h1
    have : x ∈ closure ({x} : Set X) := subset_closure rfl
    rw [← h1] at this
    exact this.2
  haveI : Finite B := hfin.to_subtype
  haveI : T1Space B := ⟨fun b => by
    rw [isClosed_induced_iff]
    exact ⟨{b.1}, hcl b.1 b.2, by ext c; simp [Subtype.ext_iff]⟩⟩
  exact topologicalKrullDim_zero_of_discreteTopology B

theorem mem_baseLocus_iff (x : X) :
    x ∈ baseLocus σ ↔ ∀ i, x ∈ KLOS.Bertini.zeroLocus L (σ i) := by
  simp only [baseLocus, Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  unfold KLOS.Bertini.zeroLocus
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  rfl

/-- **Dominance of the graph map from a finite base locus.**  `X` irreducible proper over `k`,
`L` ample, `σ₀,…,σ_m ∈ Γ(X, L)` with finite base locus and `dim X = m + 1`: then `φ_σ` is
dominant.  Induction: every irreducible closed `D ⊆ X` of dimension `≥ r + 1` has image of dimension
`≥ r` (a component of `D ∩ Z(σᵢ)` has dimension `≥ dim D - 1`, and its image lies in the hyperplane
`Hᵢ`, which does not contain the image of `D`). -/
theorem isDominant_graphMap_aux [IsProper f] [IrreducibleSpace X]
    (hL : Scheme.Modules.IsAmple X L) (hfin : (baseLocus σ).Finite)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    IsDominant (graphMap σ f) := by
  haveI := Jouanolou.noetherianSpace_of_isProper (f := f)
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  set U := baseFreeOpen σ with hU
  set ψ := graphMap σ f with hψ
  have hB0 := topologicalKrullDim_finite_le_zero (isClosed_baseLocus σ) hfin
  let Yc : Set X → Set (projectiveSpaceOver m (Spec (.of k))) := fun D =>
    closure (ψ.base '' (U.ι.base ⁻¹' D))
  have hnotB : ∀ D : Set X, (1 : WithBot ℕ∞) ≤ topologicalKrullDim D → ¬ D ⊆ baseLocus σ := by
    intro D hD hsub
    have := (topologicalKrullDim_le_of_subset hsub).trans hB0
    have h1 : (1 : WithBot ℕ∞) ≤ 0 := hD.trans this
    exact absurd h1 (by norm_num)
  have hYirr : ∀ D : Set X, IsClosed D → IsIrreducible D → (1 : WithBot ℕ∞) ≤ topologicalKrullDim D →
      IsIrreducible (Yc D) := by
    intro D hD hirr h1
    obtain ⟨x, hxD, hxB⟩ := Set.not_subset.1 (hnotB D h1)
    have hne : (U.ι.base ⁻¹' D).Nonempty := ⟨⟨x, hxB⟩, hxD⟩
    have hirr' : IsIrreducible (U.ι.base ⁻¹' D) :=
      ⟨hne, (hirr.isPreirreducible.preimage U.ι.isOpenEmbedding)⟩
    exact (hirr'.image _ ψ.base.hom.continuous.continuousOn).closure
  have key : ∀ r : ℕ, ∀ D : Set X, IsClosed D → IsIrreducible D →
      ((r + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim D →
      (r : WithBot ℕ∞) ≤ topologicalKrullDim (Yc D) := by
    intro r
    induction r with
    | zero =>
      intro D hD hirr h1
      have h1' : (1 : WithBot ℕ∞) ≤ topologicalKrullDim D := by exact_mod_cast h1
      obtain ⟨x, hxD, hxB⟩ := Set.not_subset.1 (hnotB D h1')
      have hmem : ψ.base ⟨x, hxB⟩ ∈ Yc D := subset_closure ⟨⟨x, hxB⟩, hxD, rfl⟩
      let c : TopologicalSpace.IrreducibleCloseds (projectiveSpaceOver m (Spec (.of k))) :=
        ⟨closure {ψ.base ⟨x, hxB⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
      refine Top.le_dim_of_chain (RelSeries.singleton _ c) (by simp) ?_
      show closure {ψ.base ⟨x, hxB⟩} ⊆ Yc D
      exact closure_minimal (Set.singleton_subset_iff.2 hmem) isClosed_closure
    | succ r ih =>
      intro D hD hirr hd
      have hd1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim D := by
        refine le_trans ?_ hd
        exact_mod_cast Nat.le_add_left 1 (r + 1)
      have hle : topologicalKrullDim D ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
        (topologicalKrullDim_subspace_le X D).trans hdim.le
      obtain ⟨e, he, hde⟩ := exists_nat_of_bounds (a := r + 1 + 1) hd hle
      obtain ⟨x, hxD, hxB⟩ := Set.not_subset.1 (hnotB D hd1)
      obtain ⟨i, hi⟩ : ∃ i, x ∉ KLOS.Bertini.zeroLocus L (σ i) := by
        by_contra h
        push Not at h
        exact hxB ((mem_baseLocus_iff σ x).2 h)
      set I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
        (⟨D, hD⟩ : TopologicalSpace.Closeds X) with hI
      have hIs : ((I.support : TopologicalSpace.Closeds X) : Set X) = D := by
        rw [hI, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        simpa using hD.closure_eq
      have h1 := Tuple.Proved.dim_inter_zeroLocus_ge f hL I (by rw [hIs]; exact hirr) e
        (by omega) (by rw [hIs]; exact he) (σ i)
      rw [hIs] at h1
      set Z : Set X := D ∩ KLOS.Bertini.zeroLocus L (σ i) with hZ
      have hZcl : IsClosed Z := hD.inter (Jouanolou.Ratio.isClosed_zeroLocus _)
      have hunion : Z = ⋃ C ∈ Top.Comps Z, C := by
        apply Set.Subset.antisymm
        · intro y hy
          obtain ⟨C, hC, hyC⟩ := Top.exists_comp_superset hZcl (Set.singleton_subset_iff.2 hy)
            isIrreducible_singleton
          exact Set.mem_biUnion hC (hyC rfl)
        · exact Set.iUnion₂_subset fun C hC => Top.Comps.subset hC
      have h2 : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (⋃ C ∈ Top.Comps Z, C : Set X) := by
        rw [← hunion]
        refine le_trans ?_ h1
        have : r + 1 ≤ e - 1 := by omega
        exact_mod_cast this
      obtain ⟨C, hC, hdC⟩ := Top.exists_le_dim_of_biUnion (Top.Comps.finite hZcl)
        (fun C hC => Top.Comps.isClosed hZcl hC) h2
      have hCD : C ⊆ D := (Top.Comps.subset hC).trans Set.inter_subset_left
      have hCZ : C ⊆ KLOS.Bertini.zeroLocus L (σ i) :=
        (Top.Comps.subset hC).trans Set.inter_subset_right
      have h3 := ih C (Top.Comps.isClosed hZcl hC) (Top.Comps.irreducible hC) hdC
      have hsubH : Yc C ⊆ hyper i := by
        refine closure_minimal ?_ (isClosed_hyper i)
        rintro _ ⟨y, hy, rfl⟩
        exact (mem_hyper_iff σ y i).2 (hCZ hy)
      have hsubD : Yc C ⊆ Yc D :=
        closure_mono (Set.image_mono (Set.preimage_mono hCD))
      have hy₀ : ψ.base ⟨x, hxB⟩ ∈ Yc D := subset_closure ⟨⟨x, hxB⟩, hxD, rfl⟩
      have hy₀H : ψ.base ⟨x, hxB⟩ ∉ hyper i := fun h => hi ((mem_hyper_iff σ ⟨x, hxB⟩ i).1 h)
      have hss : Yc C ⊂ Yc D :=
        ⟨hsubD, fun h => hy₀H (hsubH (h hy₀))⟩
      have := Top.succ_le_dim_of_ssubset (hYirr D hD hirr hd1) isClosed_closure hss
        isClosed_closure h3
      exact_mod_cast this
  haveI : IrreducibleSpace (projectiveSpaceOver m (Spec (.of k))) := inferInstance
  have hm := key m Set.univ isClosed_univ (IrreducibleSpace.isIrreducible_univ X)
    (by rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hdim])
  have hYuniv : Yc Set.univ = Set.univ := by
    by_contra hne
    have hss : Yc Set.univ ⊂ Set.univ := ⟨Set.subset_univ _, fun h => hne (Set.univ_subset_iff.1 h)⟩
    have := Top.succ_le_dim_of_ssubset (IrreducibleSpace.isIrreducible_univ _) isClosed_univ hss
      isClosed_closure hm
    rw [(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
      Abstract.topologicalKrullDim_projectiveSpaceOver_field m] at this
    exact absurd this (by exact_mod_cast Nat.lt_irrefl m)
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  have : Set.range ψ.base = ψ.base '' (U.ι.base ⁻¹' Set.univ) := by simp
  rw [this]
  exact hYuniv

end KLOS.Ji.Fam
end
