module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.DimLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Variety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomAssembly

set_option maxSynthPendingDepth 3

/-!
# N1.1: geometric facts about `X_K` and the geometric components of `D_y ⊗ K`

All statements are for `X` a normal projective variety over `k` (`NPVar`, char 0, `k` algebraically
closed in `K(X)`) of dimension `d + 1`.  They are classical; each docstring gives the reference /
intended proof.  Here `K`, `Ω` are fields which are `k`-algebras.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

section Geometry

variable (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))

include hX hdX

/-- `X_K` is a noetherian topological space (finite type over `K`). -/
theorem noetherianSpace_XA (K : Type u) [Field K] [Algebra k K] :
    TopologicalSpace.NoetherianSpace (XA f K) :=
  by
  haveI := hX.isProper
  haveI : IsProper (pullback.snd f (specOver k K)) := inferInstance
  haveI : IsNoetherian (XA f K) := by
    haveI : LocallyOfFiniteType (pullback.snd f (specOver k K)) := inferInstance
    haveI : IsLocallyNoetherian (XA f K) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (specOver k K))
    haveI : CompactSpace (XA f K) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (specOver k K))
    exact {}
  exact IsNoetherian.noetherianSpace

/-- A closed proper subset of `X_K` (and a fortiori any subset of it) has dimension `≤ d`. -/
theorem dim_subset_le_XA (K : Type u) [Field K] [Algebra k K] (S : Set (XA f K))
    (hS : IsClosed S) (hne : S ≠ Set.univ) (U : Set (XA f K)) (hUS : U ⊆ S) :
    topologicalKrullDim U ≤ d := by
  haveI := irreducibleSpace_XA hX d hdX (f := f) K
  exact dim_subset_le (dim_XA hX d hdX K) S hS hne U hUS

theorem dim_closed_ne_univ_le (K : Type u) [Field K] [Algebra k K] (T : Set (XA f K))
    (hT : IsClosed T) (hne : T ≠ Set.univ) : topologicalKrullDim T ≤ d :=
  dim_subset_le_XA hX d hdX K T hT hne T subset_rfl

/-- `pullback.fst : X_K → X` is surjective (base change of the surjection `Spec K → Spec k`). -/
theorem fst_surjective (K : Type u) [Field K] [Algebra k K] :
    Function.Surjective (pullback.fst f (specOver k K)) :=
  fst_surjective_aux f K

/-- The generic point of `X` is not a codimension-one point. -/
theorem ne_genericPoint_of_codimOne (y : CodimOne X) : y.1 ≠ genericPoint X := by
  intro h
  have hmax : IsMax (genericPoint X) := by
    intro z _
    exact (genericPoint_spec X).specializes (Set.mem_univ z)
  have h0 : coheight (genericPoint X) = 0 := Order.coheight_eq_zero.2 hmax
  have h1 := y.2
  rw [h, h0] at h1
  exact absurd h1 (by simp)

/-- `D_y ⊗ K` is a proper (closed) subset of `X_K`. -/
theorem divA_ne_univ (K : Type u) [Field K] [Algebra k K] (y : CodimOne X) :
    divA f K y.1 ≠ Set.univ := by
  intro h
  obtain ⟨w, hw⟩ := fst_surjective_aux f K (genericPoint X)
  have hwd : w ∈ divA f K y.1 := h ▸ Set.mem_univ w
  have hη : genericPoint X ∈ closure {y.1} := hw ▸ hwd
  have h2 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hη
  have h3 : genericPoint X ⤳ y.1 := (genericPoint_spec X).specializes (Set.mem_univ _)
  exact ne_genericPoint_of_codimOne hX d hdX y (h2.antisymm h3).eq

theorem isClosed_divA (K : Type u) [Field K] [Algebra k K] (y : CodimOne X) :
    IsClosed (divA f K y.1) :=
  isClosed_closure.preimage (pullback.fst f (specOver k K)).continuous

/-- **(`D_y ⊗ K` has dimension `≤ d`)** (`D_y ⊗ K` is a proper closed subset of the irreducible
`X_K` of dimension `d + 1`). -/
theorem dim_le_divA (K : Type u) [Field K] [Algebra k K] (y : CodimOne X) (T : Set (XA f K))
    (hTD : T ⊆ divA f K y.1) : topologicalKrullDim T ≤ d :=
  dim_subset_le_XA hX d hdX K _ (isClosed_divA hX d hdX K y) (divA_ne_univ hX d hdX K y) T hTD

/-- A geometric component dominates `D_y`: its generic point lies over `y`
(`D_y ⊗ K → D_y` is flat, hence generalizing). -/
theorem fst_generic_comp (K : Type u) [Field K] [Algebra k K] (y : CodimOne X) (Γ : Set (XA f K))
    (hΓ : IsComp (divA f K y.1) Γ) (γ : XA f K) (hγ : closure {γ} = Γ) :
    pullback.fst f (specOver k K) γ = y.1 :=
  by
  have hfl : Flat (specOver k K) := by
    rw [specOver, HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  haveI : Flat (pullback.fst f (specOver k K)) := inferInstance
  have hgen := Flat.generalizingMap (pullback.fst f (specOver k K))
  have hFcl : IsClosed (divA f K y.1) :=
    isClosed_closure.preimage (pullback.fst f (specOver k K)).continuous
  have hγΓ : γ ∈ Γ := hγ ▸ subset_closure rfl
  have hx : pullback.fst f (specOver k K) γ ∈ closure {y.1} := hΓ.2.1 hγΓ
  -- `y` generalizes `fst γ`, so some generalization `γ'` of `γ` lies over `y`
  obtain ⟨γ', hγ'γ, hγ'y⟩ := hgen (show y.1 ⤳ pullback.fst f (specOver k K) γ from specializes_iff_mem_closure.2 hx)
  have hirr : IsIrreducible (closure {γ'}) := isIrreducible_singleton.closure
  have hsub : closure {γ'} ⊆ divA f K y.1 := by
    refine closure_minimal ?_ hFcl
    intro z hz
    have hz' : z = γ' := hz
    rw [hz']
    show pullback.fst f (specOver k K) γ' ∈ closure {y.1}
    rw [hγ'y]; exact subset_closure rfl
  have hΓsub : Γ ⊆ closure {γ'} := by
    rw [← hγ]; exact closure_minimal (by simpa using specializes_iff_mem_closure.1 hγ'γ) isClosed_closure
  have heq := hΓ.2.2 _ hirr hsub hΓsub
  have : γ' = γ := by
    have h1 : closure {γ'} = closure {γ} := heq.trans hγ.symm
    exact (specializes_iff_closure_subset.2 h1.le).antisymm (specializes_iff_closure_subset.2 h1.ge) |>.eq.symm
  rw [← this]; exact hγ'y

/-- **Lifting of components.**  If `K ⊆ Ω`, `Ω` algebraically closed, and `C` is a component of
`D_y ⊗ K`, then some component `Γ'` of `D_y ⊗ Ω` lies over `C`. -/
theorem exists_comp_lift (K Ω : Type u) [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (ι : K →ₐ[k] Ω) (y : CodimOne X) (C : Set (XA f K))
    (hC : IsComp (divA f K y.1) C) :
    ∃ Γ' : Set (XA f Ω), IsComp (divA f Ω y.1) Γ' ∧ xmap f ι '' Γ' ⊆ C :=
  by
  have hFclosed : ∀ (L : Type u) [Field L] [Algebra k L], IsClosed (divA f L y.1) := fun L _ _ =>
    isClosed_closure.preimage (pullback.fst f (specOver k L)).continuous
  have hCcl : IsClosed C := hC.isClosed (hFclosed K)
  obtain ⟨c, hc⟩ := hC.exists_generic (hFclosed K)
  obtain ⟨w, hw⟩ := xmap_surjective f ι c
  have hwdiv : w ∈ divA f Ω y.1 := by
    have hcC : c ∈ C := hc ▸ subset_closure rfl
    have := hC.2.1 hcC
    show pullback.fst f (specOver k Ω) w ∈ closure {y.1}
    rw [← fst_xmap f ι w, hw]
    exact this
  obtain ⟨Γ', hΓ', hwΓ'⟩ := IsComp.exists_of_mem hwdiv
  refine ⟨Γ', hΓ', ?_⟩
  obtain ⟨g', hg'⟩ := hΓ'.exists_generic (hFclosed Ω)
  -- the image of the generic point of `Γ'` generalizes `c`, hence lies in `C`
  have hmap : (xmap f ι) '' Γ' ⊆ closure {xmap f ι g'} := by
    rw [← hg']
    calc xmap f ι '' closure {g'} ⊆ closure (xmap f ι '' {g'}) :=
          image_closure_subset_closure_image (xmap f ι).continuous
      _ = closure {xmap f ι g'} := by rw [Set.image_singleton]
  have hcl : c ∈ closure {xmap f ι g'} := hw ▸ hmap ⟨w, hwΓ', rfl⟩
  have hirr : IsIrreducible (closure {xmap f ι g'}) := isIrreducible_singleton.closure
  have hsub : closure {xmap f ι g'} ⊆ divA f K y.1 := by
    refine closure_minimal ?_ (hFclosed K)
    rintro _ rfl
    show pullback.fst f (specOver k K) (xmap f ι g') ∈ closure {y.1}
    rw [fst_xmap]
    exact hΓ'.2.1 (hg' ▸ subset_closure rfl)
  have hCsub : C ⊆ closure {xmap f ι g'} := by
    rw [← hc]; exact closure_minimal (by simpa using hcl) isClosed_closure
  have heq := hC.2.2 _ hirr hsub hCsub
  exact heq ▸ hmap

/-- Every closed subset `B ⊆ D_y ⊗ K` of dimension `≥ d` contains a component of `D_y ⊗ K`
(components have dimension exactly `d`, `B` is a finite union of irreducible closed sets). -/
theorem exists_comp_subset_of_dim_ge (K : Type u) [Field K] [Algebra k K] (y : CodimOne X)
    (B : Set (XA f K)) (hB : IsClosed B) (hBD : B ⊆ divA f K y.1)
    (hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim B) :
    ∃ C : Set (XA f K), IsComp (divA f K y.1) C ∧ C ⊆ B :=
  by
  haveI := irreducibleSpace_XA hX d hdX (f := f) K
  obtain ⟨p, hpd, hpB⟩ := exists_chain_of_le_dim hB (by exact_mod_cast hdim)
  have hZD : (p.last : Set (XA f K)) ⊆ divA f K y.1 := hpB.trans hBD
  obtain ⟨Γ, hΓ, hZΓ⟩ := IsComp.exists_superset p.last.isIrreducible hZD
  refine ⟨Γ, hΓ, ?_⟩
  by_cases hΓZ : (p.last : Set (XA f K)) = Γ
  · rw [← hΓZ]; exact hpB
  · exfalso
    let Γ' : TopologicalSpace.IrreducibleCloseds (XA f K) := ⟨Γ, hΓ.1, hΓ.isClosed (isClosed_divA hX d hdX K y)⟩
    have hlt : p.last < Γ' := lt_of_le_of_ne hZΓ (fun h => hΓZ (congrArg (fun z : TopologicalSpace.IrreducibleCloseds (XA f K) => (z : Set (XA f K))) h))
    have h := chain_length_le (dim_XA hX d hdX K) (p.snoc Γ' hlt) (divA f K y.1)
      (by simpa [Γ'] using hΓ.2.1) (divA_ne_univ hX d hdX K y)
    rw [RelSeries.snoc_length] at h
    omega

/-- Existence of a component (Zorn / noetherian, `D_y ⊗ K ≠ ∅` by surjectivity of `fst`). -/
theorem exists_comp (K : Type u) [Field K] [Algebra k K] (y : CodimOne X) :
    ∃ C : Set (XA f K), IsComp (divA f K y.1) C :=
  by
  obtain ⟨x, hx⟩ : (divA f K y.1).Nonempty := by
    obtain ⟨w, hw⟩ := fst_surjective_aux f K y.1
    exact ⟨w, by rw [divA, Set.mem_preimage, hw]; exact subset_closure rfl⟩
  obtain ⟨Γ, hΓ, -⟩ := IsComp.exists_of_mem hx
  exact ⟨Γ, hΓ⟩

/-- **Galois transitivity on geometric components.**  For `Ω` algebraically closed over `k`, the
group `Aut(Ω/k)` acts transitively on the irreducible components of `D_y ⊗ Ω`
(`D_y` is integral, so `D_y ⊗ k̄` is a union of conjugate components, and transitivity passes to
`Ω`). -/
theorem exists_aut_comp (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : CodimOne X)
    (Γ Γ' : Set (XA f Ω)) (hΓ : IsComp (divA f Ω y.1) Γ) (hΓ' : IsComp (divA f Ω y.1) Γ') :
    ∃ σ : Ω ≃ₐ[k] Ω, xmap f (σ : Ω →ₐ[k] Ω) '' Γ' = Γ :=
  by
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := kapAlg f y.1
  haveI := essFiniteType_residueField f y.1
  have hg := fromSpecResidueField_comp f y.1
  have hy : Set.range (X.fromSpecResidueField y.1) = {y.1} := Scheme.range_fromSpecResidueField y.1
  obtain ⟨γ, hγ⟩ := hΓ.exists_generic (isClosed_divA hX d hdX Ω y)
  obtain ⟨γ', hγ'⟩ := hΓ'.exists_generic (isClosed_divA hX d hdX Ω y)
  exact exists_aut_comp_core (E := X.residueField y.1) (X.fromSpecResidueField y.1) hg Ω hy Γ Γ' hΓ hΓ' γ γ' hγ hγ'
    (fst_generic_comp hX d hdX Ω y Γ hΓ γ hγ) (fst_generic_comp hX d hdX Ω y Γ' hΓ' γ' hγ')

/-- **N1.5 (F3, constants field of a geometric component).**  Let `Ω = k̄`, `Γ` a component of
`D_y ⊗ k̄` with generic point `γ`, and `K ⊆ k̄` its field of definition (the fixed field of the
stabiliser of `Γ` in `Aut(k̄/k)`).  Then the image `v ∈ X_K` of `γ` is the generic point of a
`K`-irreducible component of `D_y ⊗ K`, and `κ(y) → κ(v)` is an isomorphism:
the geometric components of `D_y ⊗ k̄` correspond to the `k`-embeddings `τ : κ_0 → k̄` of the algebraic
closure `κ_0` of `k` in `κ(y)` (Galois-equivariantly), the stabiliser of `Γ` is that of `τ`, so
`K = τ(κ_0)` and `κ(v) = κ(y) ⊗_{κ_0, τ} K = κ(y)`. -/
theorem residueField_iso_node (K : Type u) [Field K] [Algebra k K]
    (ι : K →ₐ[k] AlgebraicClosure k) (y : CodimOne X) (Γ : Set (XA f (AlgebraicClosure k)))
    (hΓ : IsComp (divA f (AlgebraicClosure k) y.1) Γ) (γ : XA f (AlgebraicClosure k))
    (hγ : closure {γ} = Γ)
    (hfix : ∀ x : AlgebraicClosure k, x ∈ Set.range ι ↔ ∀ σ : AlgebraicClosure k ≃ₐ[k]
      AlgebraicClosure k, xmap f (σ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) '' Γ = Γ →
      σ x = x) :
    IsIso (Scheme.Hom.residueFieldMap (pullback.fst f (specOver k K)) (xmap f ι γ)) :=
  by
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := kapAlg f y.1
  haveI := essFiniteType_residueField f y.1
  have hg := fromSpecResidueField_comp f y.1
  have hy : Set.range (X.fromSpecResidueField y.1) = {y.1} := Scheme.range_fromSpecResidueField y.1
  exact residue_core (E := X.residueField y.1) (X.fromSpecResidueField y.1) hg (AlgebraicClosure k) hy K ι Γ hΓ γ hγ
    (fst_generic_comp hX d hdX (AlgebraicClosure k) y Γ hΓ γ hγ) hfix

end Geometry

end KLOS.Chow.N1

end
