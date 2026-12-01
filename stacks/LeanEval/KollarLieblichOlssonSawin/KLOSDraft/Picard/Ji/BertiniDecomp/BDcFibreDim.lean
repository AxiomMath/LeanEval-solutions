module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Incidence
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Dim
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.JacobsonSpace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.PolyBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.MixedFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Topo
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound

set_option maxSynthPendingDepth 3

/-!
# Fibre dimension theorem for locally constructible subsets of `X × 𝔸ᴺ` (Leaf D1c(ii))

Scheme-level and bridge lemmas used for `KLOS.Ji.dim_image_le_of_fibres`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

/-- On an irreducible set `T`, a constructible set `C` either contains a nonempty relatively open
piece of `T` or is disjoint from one. -/
theorem constructible_dichotomy {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : Topology.IsConstructible C) {T : Set X} (hT : IsIrreducible T) :
    (∃ U : Set X, IsOpen U ∧ (T ∩ U).Nonempty ∧ T ∩ U ⊆ C) ∨
      (∃ U : Set X, IsOpen U ∧ (T ∩ U).Nonempty ∧ T ∩ U ⊆ Cᶜ) := by
  induction hC using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUo _ =>
    by_cases h : (T ∩ U).Nonempty
    · exact Or.inl ⟨U, hUo, h, fun x hx => hx.2⟩
    · refine Or.inr ⟨Set.univ, isOpen_univ, by simpa using hT.nonempty, fun x hx hxU => h ⟨x, hx.1, hxU⟩⟩
  | union s hs t ht ihs iht =>
    rcases ihs with h | ⟨U1, hU1, hn1, h1⟩
    · obtain ⟨U, hU, hn, h⟩ := h
      exact Or.inl ⟨U, hU, hn, h.trans Set.subset_union_left⟩
    rcases iht with ⟨U, hU, hn, h⟩ | ⟨U2, hU2, hn2, h2⟩
    · exact Or.inl ⟨U, hU, hn, h.trans Set.subset_union_right⟩
    · have hn := hT.2 U1 U2 hU1 hU2 hn1 hn2
      refine Or.inr ⟨U1 ∩ U2, hU1.inter hU2, hn, fun y hy hys => ?_⟩
      rcases hys with hys | hys
      · exact h1 ⟨hy.1, hy.2.1⟩ hys
      · exact h2 ⟨hy.1, hy.2.2⟩ hys
  | compl s hs ih =>
    rcases ih with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using h)

/-- A (locally constructible) set which is dense in an irreducible closed `Z` contains a nonempty
open piece of `Z`: the generic point of `Z` lies in `A`, and `A ∩ Z` is constructible in `Z`. -/
theorem exists_open_inter_subset_of_isLocallyConstructible {k : Type u} [Field k] {S : Scheme.{u}}
    (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS]
    {A : Set S} (hA : Topology.IsLocallyConstructible A) {Z : Set S}
    (hZ : IsIrreducible Z) (hZc : IsClosed Z) (hZA : Z ⊆ closure A)
    (hmax : ∀ T : Set S, IsIrreducible T → T ⊆ closure A → Z ⊆ T → T = Z) :
    ∃ W : Set S, IsOpen W ∧ (Z ∩ W).Nonempty ∧ Z ∩ W ⊆ A := by
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian gS
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ hZc
  have hηZ : η ∈ Z := hη.mem
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  haveI : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hVN : TopologicalSpace.NoetherianSpace (V : Set S) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen V hV
  obtain ⟨U, hUn, hUo, hUc⟩ := hA η
  have hηU : η ∈ U := mem_of_mem_nhds hUn
  set O : Set S := (V : Set S) ∩ U with hO
  have hOo : IsOpen O := V.isOpen.inter hUo
  have hηO : η ∈ O := ⟨hηV, hηU⟩
  have hOU : O ⊆ U := Set.inter_subset_right
  have hCO : Topology.IsConstructible ((Subtype.val : O → S) ⁻¹' A) := by
    have h1 := hUc.preimage_of_isOpenEmbedding
      (Topology.IsOpenEmbedding.inclusion hOU (hOo.preimage continuous_subtype_val))
    exact h1
  have hTirr : IsIrreducible ((Subtype.val : O → S) ⁻¹' Z) := by
    have : IsIrreducible Z := hZ
    refine ⟨⟨⟨η, hηO⟩, hηZ⟩, ?_⟩
    exact hZ.2.preimage hOo.isOpenEmbedding_subtypeVal
  rcases constructible_dichotomy hCO hTirr with ⟨U', hU', ⟨z, hzT, hzU⟩, hsub⟩ | ⟨U', hU', ⟨z, hzT, hzU⟩, hsub⟩
  · refine ⟨Subtype.val '' U', hOo.isOpenMap_subtype_val _ hU', ⟨z.1, hzT, z, hzU, rfl⟩, ?_⟩
    rintro x ⟨hxZ, u, hu, rfl⟩
    exact hsub ⟨hxZ, hu⟩
  · exfalso
    set U'' : Set S := Subtype.val '' U' with hU''
    have hU''o : IsOpen U'' := hOo.isOpenMap_subtype_val _ hU'
    have hzU'' : z.1 ∈ U'' := ⟨z, hzU, rfl⟩
    have hηU'' : η ∈ U'' := by
      have : η ⤳ z.1 := by
        have : z.1 ∈ closure {η} := hη.def ▸ hzT
        exact specializes_iff_mem_closure.2 this
      exact this.mem_open hU''o hzU''
    set P : Set S := A ∩ U'' with hP
    have hPA : P ⊆ A := Set.inter_subset_left
    have hPV : P ⊆ (V : Set S) := fun x hx => by
      obtain ⟨u, -, rfl⟩ := hx.2
      exact u.2.1
    have hPZ : ∀ x ∈ P, x ∉ Z := fun x hx hxZ => by
      obtain ⟨u, hu, rfl⟩ := hx.2
      exact hsub ⟨hxZ, hu⟩ hx.1
    haveI : TopologicalSpace.NoetherianSpace P := TopologicalSpace.NoetherianSpace.of_subset hPV
    obtain ⟨F, hFf, hFc, hFi, hFU⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
        (isClosed_univ (X := P))
    have hηP : η ∈ closure P := by
      have : η ∈ closure A := hZA hηZ
      rw [mem_closure_iff] at this ⊢
      intro o ho hηo
      obtain ⟨x, hxo, hxA⟩ := this (o ∩ U'') (ho.inter hU''o) ⟨hηo, hηU''⟩
      exact ⟨x, hxo.1, hxA, hxo.2⟩
    have hPeq : P = ⋃ T ∈ F, Subtype.val '' T := by
      ext x
      constructor
      · intro hx
        have : (⟨x, hx⟩ : P) ∈ ⋃₀ F := by rw [← hFU]; exact Set.mem_univ _
        obtain ⟨T, hT, hxT⟩ := this
        exact Set.mem_biUnion hT ⟨_, hxT, rfl⟩
      · intro hx
        obtain ⟨T, -, y, -, rfl⟩ := Set.mem_iUnion₂.1 hx
        exact y.2
    rw [hPeq, hFf.closure_biUnion] at hηP
    obtain ⟨T, hTF, hηT⟩ := Set.mem_iUnion₂.1 hηP
    have hirr : IsIrreducible (Subtype.val '' T : Set S) :=
      (hFi T hTF).image _ continuous_subtype_val.continuousOn
    have hsubA : (Subtype.val '' T : Set S) ⊆ A := by
      rintro _ ⟨y, -, rfl⟩
      exact hPA y.2
    have hZsub : Z ⊆ closure (Subtype.val '' T : Set S) := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 hηT) isClosed_closure
    have heq := hmax _ hirr.closure ((closure_mono hsubA)) hZsub
    obtain ⟨t, ht⟩ := (hFi T hTF).nonempty
    exact hPZ t.1 t.2 (heq ▸ subset_closure ⟨t, ht, rfl⟩)

/-- **A fibre-dimension bound at closed points of the target holds at every fibre.**  For `q`
locally of finite type between Jacobson schemes, if every fibre over a closed point has dimension
`≤ m`, then so has every fibre (upper semicontinuity of the local fibre dimension). -/
theorem dim_fiber_le_of_closedPoint_fibres {S X : Scheme.{u}} (q : S ⟶ X)
    [LocallyOfFiniteType q] [JacobsonSpace S] [JacobsonSpace X] {m : ℕ}
    (h : ∀ x : X, IsClosed {x} → topologicalKrullDim (q.fiber x) ≤ (m : WithBot ℕ∞)) (y : X) :
    topologicalKrullDim (q.fiber y) ≤ (m : WithBot ℕ∞) := by
  have hloc := fiberDimensionAt_le_of_isClosed_singleton_target q h
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z ↦ ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  have hxy : q (q.fiberι y z) = y := by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun q' : q.fiber y ⟶ X ↦ q' z) (q.fiber_fac y)
  let x := q.fiberι y z
  let e : q.fiber y ≃ₜ q.fiber (q x) :=
    (q.fiberHomeo y).trans <| (Homeomorph.setCongr (by rw [hxy])).trans <|
      (q.fiberHomeo (q x)).symm
  have hez : e z = q.asFiber x := by
    apply (q.fiberι (q x)).isEmbedding.injective
    rfl
  rw [topologicalKrullDimAt_eq_of_homeomorph e z, hez]
  exact hloc x

/-- **Key scheme-level step.**  Let `Z ⊆ S` be irreducible closed and `W ⊆ S` open with `Z ∩ W`
nonempty.  If the fibres of `Z ∩ W` over the closed points of `B` have dimension `≤ m` and
`dim B ≤ n`, then `dim Z ≤ n + m`.  (Upper semicontinuity of fibre dimension of the reduced
subscheme `Z ∩ W → B` at closed points gives the bound at the generic point, then the dimension
formula `dim_formula`.) -/
theorem dim_le_of_open_inter_fibres {k : Type u} [Field k] {S B : Scheme.{u}}
    (gS : S ⟶ Spec (.of k)) (gB : B ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gB] [QuasiCompact gB]
    (p : S ⟶ B) (hp : p ≫ gB = gS) {Z : Set S} (hZ : IsIrreducible Z) (hZc : IsClosed Z)
    {W : Set S} (hW : IsOpen W) (hne : (Z ∩ W).Nonempty) {n m : ℕ}
    (hB : topologicalKrullDim B ≤ (n : WithBot ℕ∞))
    (hfib : ∀ b : B, IsClosed ({b} : Set B) →
      topologicalKrullDim (Z ∩ W ∩ p ⁻¹' {b} : Set S) ≤ (m : WithBot ℕ∞)) :
    topologicalKrullDim Z ≤ ((n + m : ℕ) : WithBot ℕ∞) := by
  obtain ⟨z0, hz0Z, hz0W⟩ := hne
  set I := Scheme.IdealSheafData.vanishingIdeal (X := S) ⟨Z, hZc⟩ with hI
  haveI : IsIntegral I.subscheme :=
    KLOS.Bertini.Tuple.Proved.isIntegral_subscheme_vanishingIdeal hZc hZ
  have hrange : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  haveI : LocallyOfFiniteType (I.subschemeι ≫ gS) := inferInstance
  haveI : QuasiCompact (I.subschemeι ≫ gS) := inferInstance
  haveI : LocallyOfFiniteType p := by
    have : LocallyOfFiniteType (p ≫ gB) := by rw [hp]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := p) (g := gB) this
  let U : S.Opens := ⟨W, hW⟩
  let V' : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ U
  let g : V'.toScheme ⟶ S := V'.ι ≫ I.subschemeι
  let q : V'.toScheme ⟶ B := g ≫ p
  have hrg : Set.range g.base = Z ∩ W := by
    have h1 : Set.range g.base = I.subschemeι.base '' (I.subschemeι.base ⁻¹' W) := by
      simp only [g, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      congr 1
      exact V'.range_ι
    rw [h1, Set.image_preimage_eq_inter_range, hrange, Set.inter_comm]
  have hgemb : Topology.IsEmbedding g.base := g.isEmbedding
  haveI : LocallyOfFiniteType (V'.ι ≫ I.subschemeι ≫ gS) := inferInstance
  haveI : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ gS)
  haveI : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ gS)
  haveI : IsNoetherian I.subscheme := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace I.subscheme := inferInstance
  haveI : CompactSpace V'.toScheme := inferInstanceAs (CompactSpace ↥(V' : Set I.subscheme))
  haveI : QuasiCompact (V'.ι ≫ I.subschemeι ≫ gS) := (quasiCompact_iff_compactSpace _).2 inferInstance
  haveI : JacobsonSpace V'.toScheme := LocallyOfFiniteType.jacobsonSpace (V'.ι ≫ I.subschemeι ≫ gS)
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace gB
  haveI : LocallyOfFiniteType q := inferInstance
  have hfibq : ∀ b : B, IsClosed ({b} : Set B) →
      topologicalKrullDim (q.fiber b) ≤ (m : WithBot ℕ∞) := by
    intro b hb
    rw [(q.fiberHomeo b).isHomeomorph.topologicalKrullDim_eq]
    have h2 : g.base '' (q.base ⁻¹' {b}) = Z ∩ W ∩ p ⁻¹' {b} := by
      have : q.base ⁻¹' {b} = g.base ⁻¹' (p.base ⁻¹' {b}) := rfl
      rw [this, Set.image_preimage_eq_inter_range, hrg, Set.inter_comm]
    have := ((hgemb.homeomorphImage (q.base ⁻¹' {b})).trans
      (Homeomorph.setCongr h2)).isHomeomorph.topologicalKrullDim_eq
    rw [this]
    exact hfib b hb
  have hall := dim_fiber_le_of_closedPoint_fibres q hfibq
  obtain ⟨x0, hx0⟩ : z0 ∈ Set.range I.subschemeι.base := by rw [hrange]; exact hz0Z
  haveI : Nonempty V'.toScheme := ⟨⟨x0, by show I.subschemeι.base x0 ∈ W; rw [hx0]; exact hz0W⟩⟩
  haveI : IrreducibleSpace V'.toScheme := inferInstance
  have hq : q ≫ gB = V'.ι ≫ I.subschemeι ≫ gS := by simp [q, g, hp]
  set v : V'.toScheme := genericPoint V'.toScheme with hv
  have hζ : closure (q.base '' (Set.univ : Set V'.toScheme)) = closure {q.base v} :=
    ((genericPoint_spec V'.toScheme).image q.base.hom.continuous).def.symm
  have hform := KLOS.Chow.N2.dim_formula (V'.ι ≫ I.subschemeι ≫ gS) gB q hq (T := Set.univ)
    (IrreducibleSpace.isIrreducible_univ _) isClosed_univ (q.base v) hζ
  have hV : topologicalKrullDim V'.toScheme ≤ ((n + m : ℕ) : WithBot ℕ∞) := by
    rw [← (Homeomorph.Set.univ V'.toScheme).isHomeomorph.topologicalKrullDim_eq, hform,
      Set.univ_inter]
    have h1 : topologicalKrullDim (closure {q.base v} : Set B) ≤ (n : WithBot ℕ∞) :=
      (topologicalKrullDim_subspace_le B _).trans hB
    have h2 : topologicalKrullDim (q.base ⁻¹' {q.base v} : Set V'.toScheme) ≤ (m : WithBot ℕ∞) := by
      rw [← (q.fiberHomeo (q.base v)).isHomeomorph.topologicalKrullDim_eq]
      exact hall _
    calc _ ≤ (n : WithBot ℕ∞) + (m : WithBot ℕ∞) := add_le_add h1 h2
      _ = _ := by norm_cast
  have hZX : topologicalKrullDim Z = topologicalKrullDim I.subscheme := by
    have := ((I.subschemeι.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hrange)).isHomeomorph.topologicalKrullDim_eq
    exact this.symm
  have hVX : topologicalKrullDim V'.toScheme = topologicalKrullDim I.subscheme :=
    KLOS.Ji.Abstract.topologicalKrullDim_open_eq (I.subschemeι ≫ gS) V' ⟨v⟩
  rw [hZX, ← hVX]
  exact hV

/-- A maximal irreducible subset of `Y` containing a given irreducible subset of `Y`. -/
theorem exists_maximal_irreducible {α : Type*} [TopologicalSpace α] {Y Z' : Set α}
    (hZ' : IsIrreducible Z') (hsub : Z' ⊆ Y) :
    ∃ Z : Set α, IsIrreducible Z ∧ Z' ⊆ Z ∧ Z ⊆ Y ∧
      ∀ T : Set α, IsIrreducible T → T ⊆ Y → Z ⊆ T → T = Z := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty { t : Set α | IsPreirreducible t ∧ t ⊆ Y }
    (fun c hc hcc _ =>
      ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ => by
        obtain ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
        obtain ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
        rcases hcc.total hpc hqc with hpq | hqp
        · obtain ⟨x, hxp, hxuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
          exact ⟨x, Set.mem_sUnion_of_mem hxp hqc, hxuv⟩
        · obtain ⟨x, hxp, hxuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
          exact ⟨x, Set.mem_sUnion_of_mem hxp hpc, hxuv⟩,
        Set.sUnion_subset fun t ht => (hc ht).2⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩)
    Z' ⟨hZ'.isPreirreducible, hsub⟩
  refine ⟨m, ⟨?_, hm.prop.1⟩, hsm, hm.prop.2, fun T hT hTY hmT => ?_⟩
  · exact hZ'.nonempty.mono hsm
  · exact (hm.eq_of_le ⟨hT.isPreirreducible, hTY⟩ hmT).symm

section FibreAux

/-- Jacobson step: if `C` contains a germ `O ∩ closure {y}` at `y`, then `y` lies in the closure
of the closed points of `C`. -/
theorem mem_closure_inter_closedPoints_of_germ {Y : Type*} [TopologicalSpace Y] [JacobsonSpace Y]
    {C O : Set Y} {y : Y} (hO : IsOpen O) (hyO : y ∈ O) (hsub : O ∩ closure {y} ⊆ C) :
    y ∈ closure (C ∩ closedPoints Y) := by
  have hlc : IsLocallyClosed (O ∩ closure {y}) :=
    hO.isLocallyClosed.inter isClosed_closure.isLocallyClosed
  have h := JacobsonSpace.closure_inter_closedPoints_eq_closure hlc
  have hy : y ∈ closure (O ∩ closure {y}) := subset_closure ⟨hyO, subset_closure rfl⟩
  rw [← h] at hy
  exact closure_mono (Set.inter_subset_inter_left _ hsub) hy

/-- A subset of the zero locus of an ideal has topological dimension at most `dim R/I`. -/
theorem topologicalKrullDim_le_ringKrullDim_quotient {R : Type*} [CommRing R] (I : Ideal R)
    (S : Set (PrimeSpectrum R)) (hS : S ⊆ PrimeSpectrum.zeroLocus (I : Set R)) :
    topologicalKrullDim S ≤ ringKrullDim (R ⧸ I) := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hemb := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I) _ hsurj
  have hrange : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [_root_.range_comap_of_surjective _ _ hsurj, Ideal.mk_ker]
  have hex : ∀ s : S, ∃ t, PrimeSpectrum.comap (Ideal.Quotient.mk I) t = s.1 := fun s => by
    have : s.1 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := hrange ▸ hS s.2
    exact this
  choose g hg using hex
  have hcont : Continuous g := by
    rw [hemb.isEmbedding.continuous_iff]
    have : (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ∘ g = Subtype.val := funext hg
    rw [this]; exact continuous_subtype_val
  have hind : Topology.IsInducing g := by
    refine Topology.IsInducing.of_comp hcont hemb.continuous ?_
    have : (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ∘ g = Subtype.val := funext hg
    rw [this]; exact Topology.IsInducing.subtypeVal
  calc topologicalKrullDim S ≤ topologicalKrullDim (PrimeSpectrum (R ⧸ I)) :=
        hind.topologicalKrullDim_le
    _ = ringKrullDim (R ⧸ I) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _

/-- Monotonicity of the topological Krull dimension for subsets. -/
theorem topologicalKrullDim_mono_set {Y : Type*} [TopologicalSpace Y] {A B : Set Y} (h : A ⊆ B) :
    topologicalKrullDim A ≤ topologicalKrullDim B := by
  have : Topology.IsInducing (Set.inclusion h) := by
    refine Topology.IsInducing.of_comp (continuous_inclusion h) continuous_subtype_val ?_
    exact Topology.IsInducing.subtypeVal
  exact this.topologicalKrullDim_le

end FibreAux

section PolyAux

variable {k : Type u} [Field k] {ι : Type*}

/-- The prime ideal `ker (eval a)` as a point of `Spec k[ι]`. -/
theorem dim_le_ringKrullDim_vanishingIdeal (A : Set (ι → k))
    (Q S : Set (PrimeSpectrum (MvPolynomial ι k)))
    (hQ : ∀ q ∈ Q, ∃ a ∈ A, q.asIdeal = RingHom.ker (MvPolynomial.eval a))
    (hS : S ⊆ closure Q) :
    topologicalKrullDim S ≤ ringKrullDim (MvPolynomial ι k ⧸ MvPolynomial.vanishingIdeal k A) := by
  refine topologicalKrullDim_le_ringKrullDim_quotient _ S ?_
  refine hS.trans ?_
  rw [(PrimeSpectrum.isClosed_zeroLocus _).closure_subset_iff]
  intro q hq
  obtain ⟨a, ha, hqa⟩ := hQ q hq
  rw [PrimeSpectrum.mem_zeroLocus]
  intro p hp
  rw [SetLike.mem_coe] at hp
  show p ∈ q.asIdeal
  rw [hqa, RingHom.mem_ker]
  exact (MvPolynomial.mem_vanishingIdeal_iff.1 hp) a ha

/-- Reindexing the variables of a polynomial ring does not change the dimension of the quotient by
a vanishing ideal. -/
theorem ringKrullDim_vanishingIdeal_reindex {κ : Type*} (e : κ ≃ ι) (B : Set (κ → k)) :
    ringKrullDim (MvPolynomial ι k ⧸ MvPolynomial.vanishingIdeal k ((fun b => b ∘ e.symm) '' B)) =
      ringKrullDim (MvPolynomial κ k ⧸ MvPolynomial.vanishingIdeal k B) := by
  let f : MvPolynomial κ k ≃+* MvPolynomial ι k := (MvPolynomial.renameEquiv k e).toRingEquiv
  have hmap : (MvPolynomial.vanishingIdeal k B).map f =
      MvPolynomial.vanishingIdeal k ((fun b => b ∘ e.symm) '' B) := by
    ext p
    rw [Ideal.mem_map_iff_of_surjective f f.surjective]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hq ⊢
      rintro _ ⟨b, hb, rfl⟩
      have := hq b hb
      change MvPolynomial.eval (b ∘ e.symm) (MvPolynomial.rename e q) = 0
      rw [MvPolynomial.eval_rename]
      simpa [Function.comp_def] using this
    · intro hp
      refine ⟨f.symm p, ?_, f.apply_symm_apply p⟩
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro b hb
      have := MvPolynomial.mem_vanishingIdeal_iff.1 hp (b ∘ e.symm) ⟨b, hb, rfl⟩
      have h2 : f (f.symm p) = p := f.apply_symm_apply p
      rw [← h2] at this
      change MvPolynomial.eval (b ∘ e.symm) (MvPolynomial.rename e (f.symm p)) = 0 at this
      rw [MvPolynomial.eval_rename] at this
      simpa [Function.comp_def] using this
  have := ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (MvPolynomial.vanishingIdeal k B)
    (MvPolynomial.vanishingIdeal k ((fun b => b ∘ e.symm) '' B)) f hmap.symm)
  exact this.symm

end PolyAux

section FibreScheme

open KLOS.Lsim.Avoid CategoryTheory.Limits

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
  (V : ∀ i, KLOS.Bertini.LinSys f (L i)) [∀ i, FiniteDimensional k (V i)]

/-- Every closed point of the parameter space `𝔸(ι; Spec k)` over an algebraically closed field is a
rational point `ratPoint a`. -/
theorem exists_ratPoint_of_isClosed [IsAlgClosed k] (z : ParamSpace f L V) (hz : IsClosed {z}) :
    ∃ a : Idx f L V → k, ∀ p : Spec (.of k), ratPoint a p = z := by
  haveI : Finite (Idx f L V) := inferInstance
  haveI : LocallyOfFiniteType (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) := inferInstance
  set u := pointOfClosedPoint (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) z hz with hu
  have hu1 : u ≫ (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) = 𝟙 _ := pointOfClosedPoint_comp _ z hz
  refine ⟨fun j => (Scheme.ΓSpecIso (.of k)).hom (u.appTop (AffineSpace.coord _ j)), fun p => ?_⟩
  have : ratPoint (fun j => (Scheme.ΓSpecIso (.of k)).hom (u.appTop (AffineSpace.coord _ j))) = u := by
    refine AffineSpace.hom_ext ?_ fun j => ?_
    · rw [ratPoint, AffineSpace.homOfVector_over, hu1]
    · rw [ratPoint, AffineSpace.homOfVector_appTop_coord]
      simp
  rw [this]
  exact pointOfClosedPoint_apply _ z hz p


theorem isPullback_totalSpace :
    IsPullback (𝔸(Idx f L V; X) ↘ X) (totalToParam f L V)
      f (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) :=
  (AffineSpace.isPullback_map (n := Idx f L V) f).flip

/-- The section `𝔸ⁿ_k ⟶ 𝔸(ι; X)` over a rational point `u` of `X`: the inclusion of the fibre. -/
def fibreSec (u : Spec (.of k) ⟶ X) (hu : u ≫ f = 𝟙 _) : ParamSpace f L V ⟶ TotalSpace f L V :=
  (isPullback_totalSpace f L V).lift ((𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) ≫ u) (𝟙 _)
    (by simp [hu])

variable {f L V}
variable {u : Spec (.of k) ⟶ X} (hu : u ≫ f = 𝟙 _)
include hu

@[reassoc (attr := simp)]
theorem fibreSec_π : fibreSec f L V u hu ≫ (𝔸(Idx f L V; X) ↘ X) =
    (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) ≫ u :=
  (isPullback_totalSpace f L V).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibreSec_q : fibreSec f L V u hu ≫ totalToParam f L V = 𝟙 _ :=
  (isPullback_totalSpace f L V).lift_snd _ _ _

theorem isPullback_fibreSec : IsPullback (fibreSec f L V u hu)
    (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) (𝔸(Idx f L V; X) ↘ X) u := by
  refine IsPullback.of_right (h₁₁ := fibreSec f L V u hu) (h₁₂ := totalToParam f L V)
    (h₂₁ := u) (h₂₂ := f) ?_ ?_ (isPullback_totalSpace f L V).flip
  · rw [fibreSec_q, hu]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · simp

theorem range_fibreSec : Set.range (fibreSec f L V u hu) =
    (𝔸(Idx f L V; X) ↘ X) ⁻¹' Set.range u := by
  have h := isPullback_fibreSec (f := f) (L := L) (V := V) hu
  have e' : ∀ x, fibreSec f L V u hu x = pullback.fst (𝔸(Idx f L V; X) ↘ X) u
      (h.isoPullback.hom x) := fun x => by
    rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]
  have h2 : Set.range (fibreSec f L V u hu) = Set.range (pullback.fst (𝔸(Idx f L V; X) ↘ X) u) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨h.isoPullback.hom x, (e' x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨h.isoPullback.inv z, ?_⟩
      have : h.isoPullback.hom (h.isoPullback.inv z) = z := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      rw [e', this]
  rw [h2, Scheme.Pullback.range_fst]

theorem tuplePoint_comp_fibreSec (s : ∀ i, V i) :
    tuplePoint f L V s ≫ fibreSec f L V u hu = u ≫ tupleSection f L V s := by
  refine (isPullback_totalSpace f L V).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreSec_π, tupleSection_over, Category.comp_id,
      ← Category.assoc, tuplePoint_over, Category.id_comp]
  · rw [Category.assoc, Category.assoc, fibreSec_q, Category.comp_id, tupleSection_comm,
      reassoc_of% hu]


omit hu in
/-- The ideal of the point of `Spec k[ι]` corresponding to a rational point. -/
theorem asIdeal_homeo_ratPoint {ι : Type u} (a : ι → k) (p : Spec (.of k)) :
    (Scheme.homeoOfIso (AffineSpace.SpecIso ι (.of k)) (ratPoint a p)).asIdeal =
      RingHom.ker (MvPolynomial.eval a) := by
  let e := AffineSpace.SpecIso ι (.of k)
  have hk : Scheme.homeoOfIso e (ratPoint a p) =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) p := by
    rw [ratPoint_eq_specMap_eval]
    show e.hom.base (e.inv.base ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))).base p)) = _
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl
  rw [hk]
  have hp0 : PrimeSpectrum.asIdeal (R := k) p = ⊥ :=
    @Ideal.eq_bot_of_prime k _ (PrimeSpectrum.asIdeal (R := k) p) (PrimeSpectrum.isPrime (R := k) p)
  show Ideal.comap _ _ = _
  rw [hp0]; rfl

omit hu in
/-- **Fibre bridge (general form).** -/
theorem dim_fibre_le_ringKrullDim_aux [IsAlgClosed k] [LocallyOfFiniteType f] [QuasiCompact f]
    {R : Set (TotalSpace f L V)} (hR : Topology.IsLocallyConstructible R)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    topologicalKrullDim (R ∩ (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} : Set (TotalSpace f L V)) ≤
      ringKrullDim (MvPolynomial (Idx f L V) k ⧸ MvPolynomial.vanishingIdeal k
        (tupleCoords f L V '' {s : ∀ i, V i | tupleSection f L V s x ∈ R})) := by
  haveI : Finite (Idx f L V) := inferInstance
  haveI : LocallyOfFiniteType (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) := inferInstance
  haveI : JacobsonSpace (ParamSpace f L V) :=
    LocallyOfFiniteType.jacobsonSpace (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k))
  haveI : LocallyOfFiniteType ((𝔸(Idx f L V; X) ↘ X) ≫ f) := inferInstance
  haveI : QuasiCompact ((𝔸(Idx f L V; X) ↘ X) ≫ f) := inferInstance
  haveI : CompactSpace (TotalSpace f L V) :=
    QuasiCompact.compactSpace_of_compactSpace ((𝔸(Idx f L V; X) ↘ X) ≫ f)
  haveI : IsLocallyNoetherian (TotalSpace f L V) :=
    LocallyOfFiniteType.isLocallyNoetherian ((𝔸(Idx f L V; X) ↘ X) ≫ f)
  have hRc : Topology.IsConstructible R := hR.isConstructible
  set u := pointOfClosedPoint f x hx with hu_def
  have hu : u ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  have hurange : Set.range u = {x} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact pointOfClosedPoint_apply f x hx p
    · rintro rfl
      exact ⟨default, pointOfClosedPoint_apply f z hx _⟩
  set e := fibreSec f L V u hu with he
  have hrange : Set.range e = (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} := by
    rw [he, range_fibreSec hu, hurange]
  have hq : ∀ y, totalToParam f L V (e y) = y := fun y => by
    rw [he, ← Scheme.Hom.comp_apply, fibreSec_q]; rfl
  have hecont : Continuous e := e.continuous
  have hret : ∀ z : TotalSpace f L V, z ∈ (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} →
      e (totalToParam f L V z) = z := by
    intro z hz
    obtain ⟨y, rfl⟩ : z ∈ Set.range e := by rw [hrange]; exact hz
    rw [hq]
  set C : Set (ParamSpace f L V) := e ⁻¹' R with hC
  set p0 : Spec (.of k) := IsLocalRing.closedPoint k with hp0
  set A : Set (∀ i, V i) := {s | tupleSection f L V s x ∈ R} with hA
  -- Step 1: the fibre embeds in `C`
  have h1 : topologicalKrullDim (R ∩ (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} : Set (TotalSpace f L V)) ≤
      topologicalKrullDim C := by
    have hmem : ∀ z : (R ∩ (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} : Set (TotalSpace f L V)),
        totalToParam f L V z.1 ∈ C := by
      intro z
      show e (totalToParam f L V z.1) ∈ R
      rw [hret z.1 z.2.2]; exact z.2.1
    let g : (R ∩ (𝔸(Idx f L V; X) ↘ X) ⁻¹' {x} : Set (TotalSpace f L V)) → C :=
      fun z => ⟨totalToParam f L V z.1, hmem z⟩
    have hgc : Continuous g :=
      Continuous.subtype_mk ((totalToParam f L V).continuous.comp continuous_subtype_val) _
    have hind : Topology.IsInducing g := by
      refine Topology.IsInducing.of_comp hgc continuous_subtype_val ?_
      refine Topology.IsInducing.of_comp
        ((continuous_subtype_val.comp hgc)) hecont ?_
      have : e ∘ (Subtype.val ∘ g) = Subtype.val := funext fun z => hret z.1 z.2.2
      rw [this]; exact Topology.IsInducing.subtypeVal
    exact hind.topologicalKrullDim_le
  -- Step 2: `C` lies in the closure of the rational points it contains
  set Q' : Set (ParamSpace f L V) := {z | ∃ s ∈ A, tuplePoint f L V s p0 = z} with hQ'
  have hkey : ∀ s : ∀ i, V i, e (tuplePoint f L V s p0) = tupleSection f L V s x := by
    intro s
    rw [he, ← Scheme.Hom.comp_apply, tuplePoint_comp_fibreSec hu, Scheme.Hom.comp_apply, hu_def,
      pointOfClosedPoint_apply]
  have h2 : C ⊆ closure Q' := by
    intro y hy
    rcases KLOS.Chow.N2.germ_of_isConstructible hRc (e y) with
      ⟨O, hO, heyO, hsub⟩ | ⟨O, hO, heyO, hdis⟩
    · have hgerm : e ⁻¹' O ∩ closure {y} ⊆ C := by
        rintro z ⟨hzO, hzc⟩
        refine hsub ⟨hzO, ?_⟩
        have := image_closure_subset_closure_image hecont (s := {y}) ⟨z, hzc, rfl⟩
        simpa using this
      have hy' := mem_closure_inter_closedPoints_of_germ (hO.preimage hecont) heyO hgerm
      refine closure_mono ?_ hy'
      rintro z ⟨hzC, hzcl⟩
      obtain ⟨a, ha⟩ := exists_ratPoint_of_isClosed f L V z hzcl
      obtain ⟨s, rfl⟩ := KLOS.Lsim.Dense.GeomIrred.Mixed.tupleCoords_surjective f L V a
      refine ⟨s, ?_, ha p0⟩
      show tupleSection f L V s x ∈ R
      rw [← hkey s]
      have : tuplePoint f L V s p0 = z := ha p0
      rw [this]; exact hzC
    · exact absurd hy (hdis (e y) heyO (subset_closure rfl))
  -- Step 3: pass to `Spec k[ι]`
  let h := Scheme.homeoOfIso (AffineSpace.SpecIso (Idx f L V) (.of k))
  have h3 : topologicalKrullDim C ≤ topologicalKrullDim (h '' C) := by
    let g : C → (h '' C) := fun c => ⟨h c.1, c.1, c.2, rfl⟩
    have hgc : Continuous g :=
      Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
    have hind : Topology.IsInducing g := by
      refine Topology.IsInducing.of_comp hgc continuous_subtype_val ?_
      exact h.isInducing.comp Topology.IsInducing.subtypeVal
    exact hind.topologicalKrullDim_le
  have h4 := dim_le_ringKrullDim_vanishingIdeal (tupleCoords f L V '' A) (h '' Q') (h '' C)
    (by
      rintro q ⟨z, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨tupleCoords f L V s, ⟨s, hs, rfl⟩, asIdeal_homeo_ratPoint _ p0⟩)
    ((Set.image_mono h2).trans (image_closure_subset_closure_image h.continuous))
  exact h1.trans (h3.trans h4)
end FibreScheme

/-- **Fibre dimension theorem (closed points).**  Let `p : S ⟶ B` be a morphism of finite type
`k`-schemes, `dim B ≤ n`, and `A ⊆ S` locally constructible such that every fibre of `A` over a
closed point `b` of `B` satisfies `dim (A ∩ p⁻¹ b) + n + d ≤ c`.  Then `dim (closure A) + d ≤ c`.
Proof: every irreducible component `Z` of `closure A` has its generic point in `A` (constructible),
so `A ∩ Z` contains a dense open `U` of `Z` (hence closed points of `S` of `U`, Jacobson, mapping to
closed points `b`).  By `KLOS.Chow.N2.dim_formula`/the dimension inequality for fibres at a closed
point, `dim Z ≤ dim closure{p ζ} + dim (U ∩ p⁻¹ b) ≤ n + (c - n - d)`. -/
theorem dim_closure_add_le_of_closedPoint_fibres {k : Type u} [Field k] {S B : Scheme.{u}}
    (gS : S ⟶ Spec (.of k)) (gB : B ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gB] [QuasiCompact gB]
    (p : S ⟶ B) (hp : p ≫ gB = gS) {A : Set S} (hA : Topology.IsLocallyConstructible A)
    {n d c : ℕ} (hB : topologicalKrullDim B ≤ (n : WithBot ℕ∞))
    (hfib : ∀ b : B, IsClosed ({b} : Set B) →
      topologicalKrullDim (A ∩ p ⁻¹' {b} : Set S) + (n : WithBot ℕ∞) + (d : WithBot ℕ∞) ≤
        (c : WithBot ℕ∞)) :
    topologicalKrullDim (closure A : Set S) + (d : WithBot ℕ∞) ≤ (c : WithBot ℕ∞) := by
  haveI : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace gS
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace gB
  haveI : LocallyOfFiniteType p := by
    have : LocallyOfFiniteType (p ≫ gB) := by rw [hp]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := p) (g := gB) this
  set m : ℕ := c - n - d with hm
  have key : ∀ Z' : Set S, IsIrreducible Z' → Z' ⊆ closure A →
      topologicalKrullDim Z' ≤ ((n + m : ℕ) : WithBot ℕ∞) ∧ n + d ≤ c := by
    intro Z' hZ' hsub
    obtain ⟨Z, hZ, hZ'Z, hZY, hmax⟩ := exists_maximal_irreducible hZ' hsub
    have hZc : IsClosed Z := by
      have h1 : closure Z = Z := hmax _ hZ.closure (closure_minimal hZY isClosed_closure)
        subset_closure
      rw [← h1]; exact isClosed_closure
    obtain ⟨W, hW, hne, hWA⟩ :=
      exists_open_inter_subset_of_isLocallyConstructible gS hA hZ hZc hZY hmax
    have hfib' : ∀ b : B, IsClosed ({b} : Set B) →
        topologicalKrullDim (Z ∩ W ∩ p ⁻¹' {b} : Set S) + (n : WithBot ℕ∞) + (d : WithBot ℕ∞) ≤
          (c : WithBot ℕ∞) := fun b hb =>
      le_trans (by gcongr; exact KLOS.Chow.N2.dim_mono (fun x hx => ⟨hWA ⟨hx.1.1, hx.1.2⟩, hx.2⟩))
        (hfib b hb)
    obtain ⟨x, hxZW, hx⟩ := nonempty_inter_closedPoints hne
      (hZc.isLocallyClosed.inter hW.isLocallyClosed)
    have hpx : IsClosed ({p x} : Set B) := by
      have : p x ∈ closedPoints B := p.closePoints_subset_preimage_closedPoints hx
      exact this
    have hndc : n + d ≤ c := by
      have h1 := hfib' (p x) hpx
      have h2 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (Z ∩ W ∩ p ⁻¹' {p x} : Set S) :=
        KLOS.Chow.N2.dim_nonneg ⟨x, hxZW, rfl⟩
      have h3 : ((n + d : ℕ) : WithBot ℕ∞) ≤ (c : WithBot ℕ∞) := by
        calc ((n + d : ℕ) : WithBot ℕ∞) = 0 + (n : WithBot ℕ∞) + d := by push_cast; simp
          _ ≤ _ := by gcongr
          _ ≤ _ := h1
      exact_mod_cast h3
    refine ⟨(KLOS.Chow.N2.dim_mono hZ'Z).trans ?_, hndc⟩
    refine dim_le_of_open_inter_fibres gS gB p hp hZ hZc hW hne hB fun b hb => ?_
    have h1 := hfib' b hb
    generalize topologicalKrullDim (Z ∩ W ∩ p ⁻¹' {b} : Set S) = δ at h1
    induction δ using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe δ =>
      induction δ using ENat.recTopCoe with
      | top =>
        simp [← WithBot.coe_add] at h1
        first
          | exact absurd h1 (ENat.coe_ne_top c)
          | exact absurd h1 (ENat.natCast_ne_top c)
          | exact absurd h1 (WithTop.natCast_ne_top c)
          | (norm_cast at h1; exact absurd h1 (ENat.natCast_ne_top c))
          | (norm_cast at h1; exact absurd h1 (ENat.coe_ne_top c))
          | (cases h1)
          | (norm_cast at h1; cases h1)
      | coe j =>
        have : j + n + d ≤ c := by exact_mod_cast h1
        exact_mod_cast (show j ≤ m by omega)
  by_cases hemp : (closure A).Nonempty
  · obtain ⟨a, ha⟩ := hemp
    obtain ⟨-, hndc⟩ := key {a} isIrreducible_singleton (by simpa using ha)
    have h1 : topologicalKrullDim (closure A : Set S) ≤ ((n + m : ℕ) : WithBot ℕ∞) := by
      refine BDa.dim_le_of_closure_inter fun W => ?_
      have hirr : IsIrreducible (closure (Subtype.val '' (W : Set (closure A)))) :=
        (W.isIrreducible.image _ continuous_subtype_val.continuousOn).closure
      have hsub : closure (Subtype.val '' (W : Set (closure A))) ⊆ closure A :=
        closure_minimal (by rintro _ ⟨v, -, rfl⟩; exact v.2) isClosed_closure
      have := (key _ hirr hsub).1
      refine le_trans (le_of_eq ?_) this
      rw [Set.inter_eq_left.2 hsub]
    calc _ ≤ ((n + m : ℕ) : WithBot ℕ∞) + (d : WithBot ℕ∞) := by gcongr
      _ = (c : WithBot ℕ∞) := by
        rw [← Nat.cast_add]; exact_mod_cast (show n + m + d = c by omega)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : topologicalKrullDim (closure A : Set S) = ⊥ := by
      unfold topologicalKrullDim
      rw [Order.krullDim_eq_bot_iff]
      refine ⟨fun W => ?_⟩
      obtain ⟨w, -⟩ := W.isIrreducible.nonempty
      exact Set.eq_empty_iff_forall_notMem.1 hemp w w.2
    rw [this]; simp

/-- Pulling back an irreducible closed subset contained in `C` to the subspace `C`. -/
def preimIC {B : Type*} [TopologicalSpace B] (C : Set B) (c : TopologicalSpace.IrreducibleCloseds B)
    (h : (c : Set B) ⊆ C) : TopologicalSpace.IrreducibleCloseds C where
  carrier := Subtype.val ⁻¹' (c : Set B)
  isIrreducible' := by
    obtain ⟨⟨x, hx⟩, hc⟩ := c.isIrreducible
    refine ⟨⟨⟨x, h hx⟩, hx⟩, ?_⟩
    intro u v hu hv ⟨a, haC, haU⟩ ⟨b, hbC, hbV⟩
    obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
    obtain ⟨z, hzc, hzu, hzv⟩ := hc u' v' hu' hv' ⟨a.1, haC, haU⟩ ⟨b.1, hbC, hbV⟩
    exact ⟨⟨z, h hzc⟩, hzc, hzu, hzv⟩
  isClosed' := c.isClosed.preimage continuous_subtype_val

theorem preimIC_lt {B : Type*} [TopologicalSpace B] (C : Set B)
    {c d : TopologicalSpace.IrreducibleCloseds B} (hc : (c : Set B) ⊆ C) (hd : (d : Set B) ⊆ C)
    (hlt : c < d) : preimIC C c hc < preimIC C d hd := by
  have hle : (c : Set B) ⊆ d := hlt.le
  refine lt_of_le_of_ne (fun x hx => hle hx) (fun he => hlt.ne ?_)
  apply SetLike.coe_injective
  have h1 := congrArg (fun c : TopologicalSpace.IrreducibleCloseds C =>
    Subtype.val '' (c : Set C)) he
  change Subtype.val '' (Subtype.val ⁻¹' (c : Set B)) = Subtype.val '' (Subtype.val ⁻¹' (d : Set B)) at h1
  rw [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
    Set.inter_eq_right.2 hc, Set.inter_eq_right.2 hd] at h1
  exact h1

/-- A chain of irreducible closed sets contained in `C` has length at most `dim C`. -/
theorem length_le_dim_of_subset {B : Type*} [TopologicalSpace B] (C : Set B)
    (l : LTSeries (TopologicalSpace.IrreducibleCloseds B))
    (h : ∀ i, (l i : Set B) ⊆ C) : (l.length : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  let l' : LTSeries (TopologicalSpace.IrreducibleCloseds C) :=
    { length := l.length
      toFun := fun i => preimIC C (l i) (h i)
      step := fun i => preimIC_lt C _ _ (l.step i) }
  have := LTSeries.length_le_krullDim l'
  exact_mod_cast this

/-- The image of a closed set under a universally closed morphism of finite type `k`-schemes has
dimension at most that of the set. -/
theorem dim_image_le_of_isClosedMap {k : Type u} [Field k] {S B : Scheme.{u}}
    (gS : S ⟶ Spec (.of k)) (gB : B ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gB] [QuasiCompact gB]
    (p : S ⟶ B) (hp : p ≫ gB = gS) (hpc : IsClosedMap p) {Z : Set S} (hZ : IsClosed Z) :
    topologicalKrullDim (p '' Z : Set B) ≤ topologicalKrullDim Z := by
  have hW : IsClosed (p '' Z) := hpc _ hZ
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  let m := l.map (TopologicalSpace.IrreducibleCloseds.map (Subtype.val : (p '' Z : Set B) → B)
    continuous_subtype_val)
    (TopologicalSpace.IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal)
  have hsub : ∀ i, (m i : Set B) ⊆ p '' Z := fun i => by
    show closure _ ⊆ _
    exact hW.closure_subset_iff.2 (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober (m.last).isIrreducible (m.last).isClosed
  have hζL : (m.last : Set B) = closure {ζ} := hζ.def.symm
  obtain ⟨t, htZ, hpt⟩ := hsub (Fin.last _) (hζ.mem)
  have hT : IsIrreducible (closure {t} : Set S) := isIrreducible_singleton.closure
  have hclos : closure (p '' closure {t}) = closure {ζ} := by
    rw [closure_image_closure p.continuous, Set.image_singleton, hpt]
  have h1 := KLOS.Chow.N2.dim_image_le gS gB p hp hT isClosed_closure ζ hclos
  have h2 : topologicalKrullDim (closure {t} : Set S) ≤ topologicalKrullDim Z :=
    KLOS.Chow.N2.dim_mono (hZ.closure_subset_iff.2 (by simpa using htZ))
  have h3 := length_le_dim_of_subset (closure {ζ}) m (fun i => by
    rw [← hζL]; exact m.monotone (Fin.le_last i))
  exact h3.trans (h1.trans h2)

section ParamBridge

/-- If `V(J)` (pulled back along the homeomorphism `h`) lies in `Z`, then `dim R/J ≤ dim Z`. -/
theorem ringKrullDim_quotient_le_topologicalKrullDim {P R : Type*} [TopologicalSpace P]
    [CommRing R] (J : Ideal R) (Z : Set P) (h : P ≃ₜ PrimeSpectrum R)
    (hJ : ∀ q ∈ PrimeSpectrum.zeroLocus (J : Set R), h.symm q ∈ Z) :
    ringKrullDim (R ⧸ J) ≤ topologicalKrullDim Z := by
  have hs : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  let f : PrimeSpectrum (R ⧸ J) → P := h.symm ∘ PrimeSpectrum.comap (Ideal.Quotient.mk J)
  have hf : Topology.IsInducing f :=
    h.symm.isInducing.comp (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ hs).isInducing
  have hmem : ∀ q, f q ∈ Z := fun q => by
    refine hJ _ ?_
    have : PrimeSpectrum.comap (Ideal.Quotient.mk J) q ∈
        Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := ⟨q, rfl⟩
    rwa [range_comap_of_surjective _ _ hs, Ideal.mk_ker] at this
  have hf' : Topology.IsInducing (Set.codRestrict f Z hmem) :=
    Topology.IsInducing.of_comp_iff (g := Subtype.val) Topology.IsInducing.subtypeVal |>.1 hf
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hf'.topologicalKrullDim_le

/-- A closed set containing the points `ker (eval a)`, `a ∈ B`, contains `V(I(B))`. -/
theorem symm_mem_of_mem_zeroLocus_vanishingIdeal {P σ k : Type*} [Field k] [TopologicalSpace P]
    (h : P ≃ₜ PrimeSpectrum (MvPolynomial σ k)) (Z : Set P) (hZ : IsClosed Z)
    (B : Set (σ → k))
    (hB : ∀ a ∈ B, h.symm ⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩ ∈ Z)
    (q : PrimeSpectrum (MvPolynomial σ k))
    (hq : q ∈ PrimeSpectrum.zeroLocus ((MvPolynomial.vanishingIdeal k B : _root_.Ideal _) : Set _)) :
    h.symm q ∈ Z := by
  have hc : IsClosed (h '' Z) := h.isClosedMap _ hZ
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have hJB : J ≤ MvPolynomial.vanishingIdeal k B := by
    intro g hg a ha
    have : (⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (MvPolynomial σ k)) ∈ h '' Z := ⟨_, hB a ha, by simp⟩
    rw [hJ, PrimeSpectrum.mem_zeroLocus] at this
    exact this hg
  have : q ∈ h '' Z := by
    rw [hJ, PrimeSpectrum.mem_zeroLocus] at *
    exact fun g hg => hq (hJB hg)
  obtain ⟨z, hz, rfl⟩ := this
  simpa using hz

end ParamBridge

section ParamIso

open AlgebraicGeometry.AffineSpace MvPolynomial

/-- The isomorphism `𝔸(ι; Spec k) ≅ Spec k[x_1..x_n]` attached to an equivalence `ι ≃ Fin n`. -/
noncomputable def affineSpaceIsoSpec {k : Type u} [Field k] {ι : Type u} {n : ℕ} (e : ι ≃ Fin n) :
    𝔸(ι; Spec (.of k)) ≅ Spec (.of (MvPolynomial (Fin n) k)) :=
  SpecIso ι (.of k) ≪≫ Scheme.Spec.mapIso
    (renameEquiv k e).symm.toRingEquiv.toCommRingCatIso.op

/-- A `k`-rational point `homOfVector` of affine space maps to the corresponding evaluation
point of `Spec k[x_1..x_n]`. -/
theorem homOfVector_comp_affineSpaceIsoSpec {k : Type u} [Field k] {ι : Type u} {n : ℕ}
    (e : ι ≃ Fin n) (c : ι → k) :
    homOfVector (𝟙 (Spec (.of k))) (fun j => (Scheme.ΓSpecIso (.of k)).inv (c j)) ≫
        (affineSpaceIsoSpec e).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (c ∘ e.symm))) := by
  rw [← Iso.eq_comp_inv]
  have hinv : (affineSpaceIsoSpec e).inv = Spec.map (CommRingCat.ofHom
      (renameEquiv k e).toRingEquiv.toRingHom) ≫ (SpecIso ι (.of k)).inv := by
    simp [affineSpaceIsoSpec]
    rfl
  ext1
  · simp only [homOfVector_over, hinv, Category.assoc, SpecIso_inv_over]
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  · rw [homOfVector_appTop_coord, Scheme.Hom.comp_appTop, hinv, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, SpecIso_inv_appTop_coord]
    have nat : ∀ {R S : CommRingCat.{u}} (g : R ⟶ S) (x : R),
        (Spec.map g).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (g x) := by
      intro R S g x
      have := congrArg (fun φ => φ x) (congrArg ConcreteCategory.hom
        (Scheme.ΓSpecIso_inv_naturality g))
      exact this.symm
    rw [nat, nat]
    simp

end ParamIso

section Bridge

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  (M : X.Modules) [IsInvertibleModule X M] (V : KLOS.Bertini.LinSys f M) [FiniteDimensional k V]

/-- **Fibre bridge.**  For a locally constructible `R ⊆ X × 𝔸ᴺ` and a closed point `x` of `X`
(`k` algebraically closed, so `x` is rational), the (topological) dimension of the fibre of `R` over
`x` is at most the Krull dimension of the Zariski closure of the coordinates of the rational points
`w` with `(x, w) ∈ R`.  (Fibre over `x` is `𝔸ᴺ_k`; rational points are dense in constructible
subsets, Jacobson.) -/
theorem dim_fibre_le_ringKrullDim [IsAlgClosed k] [LocallyOfFiniteType f] [QuasiCompact f]
    {R : Set (KLOS.Lsim.Avoid.TotalSpace f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V))} (hR : Topology.IsLocallyConstructible R)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    topologicalKrullDim (R ∩ (𝔸(KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V); X) ↘ X) ⁻¹' {x} :
        Set (KLOS.Lsim.Avoid.TotalSpace f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V))) ≤
      ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) ''
          {w : V | KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) (fun _ => w) x ∈ R})) := by
  let σ : Fin (Module.finrank k V) ≃
      KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) :=
    { toFun := fun j => ⟨0, ⟨j⟩⟩
      invFun := fun j => j.2.down
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨j⟩⟩ => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl }
  refine (KLOS.Ji.dim_fibre_le_ringKrullDim_aux (f := f) (L := fun _ : Fin 1 => M) (V := fun _ : Fin 1 => V) hR x hx).trans
    (le_of_eq ?_)
  have himg : KLOS.Lsim.Avoid.tupleCoords f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) ''
      {s : ∀ _ : Fin 1, V | KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) s x ∈ R} =
      (fun b => b ∘ σ.symm) '' (coords (k := k) ''
        {w : V | KLOS.Lsim.Avoid.tupleSection f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V)
          (fun _ => w) x ∈ R}) := by
    ext a
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨coords (s 0), ⟨s 0, ?_, rfl⟩, ?_⟩
      · have : s = fun _ => s 0 := funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
        rw [Set.mem_setOf_eq, ← this]; exact hs
      · funext ⟨i, ⟨t⟩⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨fun _ => w, hw, rfl⟩
  rw [himg]
  exact ringKrullDim_vanishingIdeal_reindex σ _


/-- **Parameter-space bridge.**  If a closed subset `Z` of the parameter space `𝔸ᴺ_k` contains the
rational points `tuplePoint w` for all `w ∈ A`, then the Zariski closure of the coordinates of `A`
has Krull dimension `≤ dim Z`. -/
theorem ringKrullDim_le_dim_of_tuplePoint_mem [LocallyOfFiniteType f] [QuasiCompact f]
    (A : Set V) (Z : Set (KLOS.Lsim.Avoid.ParamSpace f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V)))
    (hZ : IsClosed Z)
    (hA : ∀ w ∈ A, ∀ y : Spec (.of k),
      KLOS.Lsim.Avoid.tuplePoint f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) (fun _ => w) y ∈ Z) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' A)) ≤ topologicalKrullDim Z := by
  let e : KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) ≃
      Fin (Module.finrank k V) :=
    { toFun := fun j => j.2.down
      invFun := fun j => ⟨0, ⟨j⟩⟩
      left_inv := fun ⟨i, j⟩ => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
      right_inv := fun j => rfl }
  let h := (affineSpaceIsoSpec (k := k) e).hom.homeomorph
  refine ringKrullDim_quotient_le_topologicalKrullDim _ Z h fun q hq => ?_
  refine symm_mem_of_mem_zeroLocus_vanishingIdeal h Z hZ _ ?_ q hq
  rintro _ ⟨w, hw, rfl⟩
  let y : Spec (.of k) := ⟨⊥, inferInstance⟩
  have key := homOfVector_comp_affineSpaceIsoSpec (k := k) e
    (fun j => coords (k := k) w j.2.down)
  have hy : h (KLOS.Lsim.Avoid.tuplePoint f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V)
      (fun _ => w) y) = ⟨RingHom.ker (MvPolynomial.eval (coords (k := k) w)),
        RingHom.ker_isPrime _⟩ := by
    have hc : (fun j : KLOS.Lsim.Avoid.Idx f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V) =>
        coords (k := k) w j.2.down) ∘ e.symm = coords (k := k) w := rfl
    rw [hc] at key
    have key' : KLOS.Lsim.Avoid.tuplePoint f (fun _ : Fin 1 => M) (fun _ : Fin 1 => V)
        (fun _ => w) ≫ (affineSpaceIsoSpec e).hom =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (coords (k := k) w))) := key
    change ((affineSpaceIsoSpec e).hom) _ = _
    rw [← Scheme.Hom.comp_apply, key']
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (MvPolynomial.eval (coords (k := k) w)) (⊥ : Ideal k) = _
    exact (RingHom.ker_eq_comap_bot _).symm
  have e1 := h.symm_apply_apply (KLOS.Lsim.Avoid.tuplePoint f (fun _ : Fin 1 => M)
    (fun _ : Fin 1 => V) (fun _ => w) y)
  rw [← hy]
  exact (congrArg (· ∈ Z) e1).mpr (hA w hw y)

end Bridge

end KLOS.Ji

end
