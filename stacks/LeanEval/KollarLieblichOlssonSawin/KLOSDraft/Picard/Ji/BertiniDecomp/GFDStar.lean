module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDChart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

set_option maxSynthPendingDepth 3

/-!
# Dimension of the closure of a point in the source of a quasi-finite map to projective space
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Order Classical Stacks.ProjectiveFromSections
  Stacks.ProjectiveSpaceChartRatio Stacks.AlgebraicGeometry.ProjPolyChart
  Stacks.AlgebraicGeometry.ProjBaseChange

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

namespace KLOS.Ji.GFD

variable {k : Type u} [Field k]

/-- The closure of a point of an open subscheme has the same dimension as in the ambient scheme
(finite type over `k`). -/
theorem dim_closure_open {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (V : Y.Opens) (g : V.toScheme) :
    topologicalKrullDim (closure {V.ι g} : Set Y) =
      topologicalKrullDim (closure {g} : Set V.toScheme) := by
  rw [KLOS.Chow.N2.dim_closure_singleton f (V.ι g),
    KLOS.Chow.N2.dim_closure_singleton (V.ι ≫ f) g, KLOS.Chow.N2.DimUsc.trdegAt_comp f V.ι g]

/-- Along a locally quasi-finite morphism the closure of a point has no larger dimension than the
closure of its image. -/
theorem dim_closure_le_of_lqf {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) [LocallyQuasiFinite p] (x : S) :
    topologicalKrullDim (closure {x} : Set S) ≤ topologicalKrullDim (closure {p x} : Set R) := by
  have hT : IsIrreducible (closure {x} : Set S) := isIrreducible_singleton.closure
  have himg : closure (p '' (closure {x} : Set S)) = closure {p x} := by
    have hc : Continuous p := p.continuous
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      refine (image_closure_subset_closure_image hc).trans ?_
      rw [Set.image_singleton]
    · refine closure_minimal ?_ isClosed_closure
      rintro _ rfl
      exact subset_closure ⟨x, subset_closure rfl, rfl⟩
  have hform := KLOS.Chow.N2.dim_formula gS gR p hp hT isClosed_closure (p x) himg
  have hfib : topologicalKrullDim (closure {x} ∩ p ⁻¹' {p x} : Set S) ≤ 0 := by
    have hd : _root_.IsDiscrete (p ⁻¹' {p x}) := p.isDiscrete_preimage_singleton (p x)
    haveI : DiscreteTopology (closure {x} ∩ p ⁻¹' {p x} : Set S) :=
      (hd.mono Set.inter_subset_right).to_subtype
    exact topologicalKrullDim_zero_of_discreteTopology _
  rw [hform]
  calc _ ≤ topologicalKrullDim (closure {p x} : Set R) + 0 := by gcongr
    _ = _ := add_zero _

/-- **Chart-wise dimension bound for a quasi-finite map to projective space.**  Let `s₀..s_{n+1}`
generate `L` on `Y`, so that `φ_s : Y ⟶ ℙ^{n+1}` is locally quasi-finite.  Then for `g` in
`Y_{sᵢ}` (`i ≤ n`), `dim closure{g} ≤ dim closure{φ_t g} + 1` where `φ_t` is the map to `ℙⁿ`
given by the first `n+1` sections (linear projection from `[0:…:0:1]`). -/
theorem dim_closure_le_chart {n : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
    [Stacks.Ample.IsInvertibleModule Y L] (s : Fin (n + 2) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (ht : GeneratesStalks (fun j : Fin (n + 1) => s j.castSucc)) (f : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [TopologicalSpace.NoetherianSpace Y]
    [LocallyQuasiFinite (toPolynomialModel s hs f)] (i : Fin (n + 1)) (g : Y)
    (hg : g ∈ nvCover (fun j : Fin (n + 1) => s j.castSucc) i) :
    topologicalKrullDim (closure {g} : Set Y) ≤
      topologicalKrullDim (closure {toPolynomialModel (fun j : Fin (n + 1) => s j.castSucc) ht f g} :
        Set (AlgebraicGeometry.Proj (polyGrading k n))) + 1 := by
  set t : Fin (n + 1) → Γ(L, ⊤) := fun j => s j.castSucc with ht_def
  set V : Y.Opens := nvCover t i with hV
  set g' : V.toScheme := ⟨g, hg⟩ with hg'
  -- the two chart morphisms
  have hsq_s := chart_square s hs f (Fin.castSucc i)
  have hsq_t := chart_square t ht f i
  have hren : chartMor t ht f i = chartMor s hs f (Fin.castSucc i) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (chartIdx i)).toRingHom) := by
    unfold chartMor
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, chartPullback_rename s hs ht f i]
  -- step 1: pass to the open subscheme
  have h1 : topologicalKrullDim (closure {g} : Set Y) =
      topologicalKrullDim (closure {g'} : Set V.toScheme) := dim_closure_open f V g'
  -- step 2: quasi-finiteness of the chart map
  haveI hlqf : LocallyQuasiFinite (chartMor s hs f (Fin.castSucc i)) := by
    have : LocallyQuasiFinite (chartMor s hs f (Fin.castSucc i) ≫ chartOpen k (n + 1) (Fin.castSucc i)) := by
      rw [hsq_s]; infer_instance
    exact LocallyQuasiFinite.of_comp _ (chartOpen k (n + 1) (Fin.castSucc i))
  -- step 3: dimension along the quasi-finite chart map
  set gR := chartOpen k (n + 1) (Fin.castSucc i) ≫ projToSpecCoeff k (n + 1) with hgR
  haveI : LocallyOfFiniteType (projToSpecCoeff k (n + 1)) := by
    have := smooth_projToSpecCoeff k (n + 1)
    infer_instance
  haveI : LocallyOfFiniteType gR := inferInstance
  haveI : QuasiCompact gR := by
    haveI : CompactSpace (Spec (CommRingCat.of (MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k))) :=
      inferInstance
    exact (quasiCompact_iff_compactSpace gR).2 inferInstance
  haveI : QuasiCompact (V.ι ≫ f) := by
    haveI : CompactSpace V.toScheme := inferInstanceAs (CompactSpace ↥(V : Set Y))
    exact (quasiCompact_iff_compactSpace (V.ι ≫ f)).2 inferInstance
  have hp : chartMor s hs f (Fin.castSucc i) ≫ gR = V.ι ≫ f := by
    rw [hgR, ← Category.assoc, hsq_s, Category.assoc, toPolynomialModel_comp_projToSpecCoeff]
  have h2 := dim_closure_le_of_lqf (V.ι ≫ f) gR (chartMor s hs f (Fin.castSucc i)) hp g'
  -- step 4: algebra
  set z := chartMor s hs f (Fin.castSucc i) g' with hz
  set incl : MvPolynomial {j : Fin (n + 1) // j ≠ i} k →+*
      MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k :=
    (MvPolynomial.rename (R := k) (chartIdx i)).toRingHom with hincl
  have hgen : Function.Surjective (Polynomial.eval₂RingHom incl
      (MvPolynomial.X (⟨Fin.last (n + 1), Fin.castSucc_lt_last i |>.ne'⟩ :
        {j : Fin (n + 2) // j ≠ Fin.castSucc i}))) := by
    refine surjective_eval_rename (k := k) (chartIdx i) _ ?_
    rintro ⟨y, hy⟩ hne
    have hyl : y ≠ Fin.last (n + 1) := fun h => hne (Subtype.ext h)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hyl
    exact ⟨⟨j, fun h => hy (by rw [h])⟩, rfl⟩
  let z' : PrimeSpectrum (MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k) := z
  have h3 : topologicalKrullDim (closure {z'} : Set (PrimeSpectrum
        (MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k))) ≤
      topologicalKrullDim (closure {PrimeSpectrum.comap incl z'} : Set (PrimeSpectrum
        (MvPolynomial {j : Fin (n + 1) // j ≠ i} k))) + 1 := by
    have e1 := topologicalKrullDim_closure_singleton_primeSpectrum z'
    have e2 := topologicalKrullDim_closure_singleton_primeSpectrum (PrimeSpectrum.comap incl z')
    have e3 := ringKrullDim_quotient_le_succ incl _ hgen z'.asIdeal
    rw [e1, e2]
    exact e3
  -- step 5: back to the projective space
  have hmap : (Spec.map (CommRingCat.ofHom incl)) z = chartMor t ht f i g' := by
    rw [hren]; rfl
  have h5 := topologicalKrullDim_closure_singleton_le_of_isInducing
    (chartOpen k n i).isOpenEmbedding.isInducing (chartMor t ht f i g')
  have hpt : chartOpen k n i (chartMor t ht f i g') = toPolynomialModel t ht f g :=
    congrArg (fun φ => φ g') hsq_t
  rw [hpt] at h5
  have h3' : topologicalKrullDim (closure {z} : Set (Spec (CommRingCat.of
        (MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k)))) ≤
      topologicalKrullDim (closure {chartMor t ht f i g'} : Set (Spec (CommRingCat.of
        (MvPolynomial {j : Fin (n + 1) // j ≠ i} k)))) + 1 := by
    rw [← hmap]; exact h3
  calc topologicalKrullDim (closure {g} : Set Y)
      = topologicalKrullDim (closure {g'} : Set V.toScheme) := h1
    _ ≤ topologicalKrullDim (closure {z} : Set (Spec (CommRingCat.of
        (MvPolynomial {j : Fin (n + 2) // j ≠ Fin.castSucc i} k)))) := h2
    _ ≤ _ := h3'
    _ ≤ _ := by gcongr


/-- Dimensions of closures of points are preserved by isomorphisms of schemes. -/
theorem dim_closure_le_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (x : X) :
    topologicalKrullDim (closure {e x} : Set Y) ≤ topologicalKrullDim (closure {x} : Set X) := by
  have h := topologicalKrullDim_closure_singleton_le_of_isInducing
    (h := (inv e)) (inv e).isOpenEmbedding.isInducing (e x)
  have hx : (inv e) (e x) = x := by
    have := congrArg (fun φ => φ x) (IsIso.hom_inv_id e)
    exact this
  rwa [hx] at h

end KLOS.Ji.GFD

end
