module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

set_option maxSynthPendingDepth 3

/-!
# N2: upper semicontinuity of fibre dimension on the source

If the points of a dense subset `D` of an irreducible closed `T ⊆ S` lie on irreducible closed
subsets of dimension `≥ d` of their fibres in `T`, then the generic fibre of `T` has dimension
`≥ d` (EGA IV 13.1.3, Stacks 02FZ).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- The transcendence degree of a residue field over `k` is unchanged along a morphism which is
surjective on stalks. -/
theorem DimUsc.trdegAt_comp {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (i : Y ⟶ X)
    [SurjectiveOnStalks i] (y : Y) : trdegAt (i ≫ f) y = trdegAt f (i y) := by
  simp only [trdegAt]
  exact congrArg Cardinal.toENat (trdeg_residueField_of_surjectiveOnStalks k f i y).symm

/-- In a scheme locally of finite type over a field, the dimension of the closure of a point
`g` is at most the local dimension at any specialization `x` of `g` of any subset `F` containing
that closure. -/
theorem DimUsc.dim_closure_le_topologicalKrullDimAt {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {g x : X} (hgx : g ⤳ x) {F : Set X} (hF : closure {g} ⊆ F)
    (hxF : x ∈ F) :
    topologicalKrullDim (closure {g} : Set X) ≤ topologicalKrullDimAt F ⟨x, hxF⟩ := by
  unfold topologicalKrullDimAt
  refine le_iInf fun O => ?_
  obtain ⟨O, hxO, hO⟩ := O
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO
  have hxW : x ∈ W := hxO
  have hgW : g ∈ W := hgx.mem_open hW hxW
  let V : X.Opens := ⟨W, hW⟩
  let g' : V.toScheme := ⟨g, hgW⟩
  have h1 : topologicalKrullDim (closure {g} : Set X) =
      topologicalKrullDim (closure {g'} : Set V.toScheme) := by
    rw [dim_closure_singleton f g, dim_closure_singleton (V.ι ≫ f) g', DimUsc.trdegAt_comp f V.ι g']
    rfl
  rw [h1]
  have hmem : ∀ z : (closure {g'} : Set V.toScheme), V.ι z.1 ∈ closure {g} := fun z => by
    refine map_mem_closure V.ι.continuous z.2 (t := {g}) ?_
    intro a ha
    rw [Set.mem_singleton_iff] at ha ⊢
    rw [ha]
    rfl
  let φ : (closure {g'} : Set V.toScheme) → ((Subtype.val : F → X) ⁻¹' W) := fun z =>
    ⟨⟨V.ι z.1, hF (hmem z)⟩, by
      exact z.1.2⟩
  have hind : IsInducing φ := by
    have h2 : IsInducing ((V.ι : V.toScheme → X) ∘ (Subtype.val : (closure {g'} : Set V.toScheme) → V.toScheme)) :=
      V.ι.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal
    exact ((IsInducing.subtypeVal (t := F)).comp IsInducing.subtypeVal).of_comp_iff.mp h2
  exact hind.topologicalKrullDim_le

/-- **(D3) upper semicontinuity of fibre dimension** (EGA IV 13.1.3, Stacks 02FZ). -/
theorem dim_usc_proof {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) (ζ : R)
    (hζ : closure (p '' T) = closure {ζ}) (D : Set S) (hDT : T ⊆ closure D) (hD : D ⊆ T) (d : ℕ)
    (hDd : ∀ s ∈ D, ∃ T' : Set S, IsIrreducible T' ∧ IsClosed T' ∧ s ∈ T' ∧
      T' ⊆ T ∩ p ⁻¹' {p s} ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim T') :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) := by
  haveI : LocallyOfFiniteType (p ≫ gR) := hp ▸ inferInstance
  haveI : LocallyOfFiniteType p := LocallyOfFiniteType.of_comp (f := p) (g := gR) this
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  have hclt : closure {t} = T := ht.def
  have htT : t ∈ T := hclt ▸ subset_closure rfl
  have hpt : p t = ζ := by
    have h1 : closure (p '' T) = closure {p t} := by
      apply le_antisymm
      · have h := image_closure_subset_closure_image (s := {t}) p.continuous
        rw [Set.image_singleton, hclt] at h
        exact closure_minimal h isClosed_closure
      · exact closure_mono (Set.singleton_subset_iff.mpr ⟨t, htT, rfl⟩)
    rw [h1] at hζ
    exact (inseparable_iff_closure_eq.mpr hζ).eq
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := by
    rcases d with _ | n
    · exfalso
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) :=
        (topologicalKrullDimAt_nonneg
          (⟨t, htT, hpt⟩ : (T ∩ p ⁻¹' {ζ} : Set S))).trans
          (topologicalKrullDimAt_le_topologicalKrullDim _)
      exact absurd hlt (not_lt.mpr (by simpa using h0))
    · exact ⟨n, rfl⟩
  have hle : topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) ≤ n := by
    have : (((n + 1 : ℕ)) : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by norm_cast
    rw [this] at hlt
    exact ENat.WithBot.lt_add_one_iff.mp hlt
  -- the reduced closed subscheme structure on `T`
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨T, hTc⟩ : TopologicalSpace.Closeds S)
  let ι := I.subschemeι
  have hrange : Set.range ι = T := by
    rw [I.range_subschemeι]
    simp [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let q : I.subscheme ⟶ R := ι ≫ p
  have hqapp : ∀ z, q z = p (ι z) := fun z => rfl
  obtain ⟨t', ht'⟩ : t ∈ Set.range ι := hrange ▸ htT
  have hU := isOpen_setOf_fiberDimensionAt_le q n
  -- the generic point lies in the open locus
  have ht'U : topologicalKrullDimAt (q.fiber (q t')) (q.asFiber t') ≤ n := by
    refine (topologicalKrullDimAt_le_topologicalKrullDim _).trans ?_
    rw [IsHomeomorph.topologicalKrullDim_eq _ (q.fiberHomeo (q t')).isHomeomorph]
    refine le_trans ?_ hle
    let ψ : (q ⁻¹' {q t'}) → (T ∩ p ⁻¹' {ζ} : Set S) := fun z =>
      ⟨ι z.1, hrange ▸ ⟨z.1, rfl⟩, by
        have h := z.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hqapp, ht', hpt] at h
        exact h⟩
    have hind : IsInducing ψ := by
      have h2 : IsInducing ((ι : I.subscheme → S) ∘ (Subtype.val : (q ⁻¹' {q t'}) → I.subscheme)) :=
        ι.isEmbedding.isInducing.comp IsInducing.subtypeVal
      exact (IsInducing.subtypeVal (t := (T ∩ p ⁻¹' {ζ} : Set S))).of_comp_iff.mp h2
    exact hind.topologicalKrullDim_le
  obtain ⟨W, hW, hWU⟩ := ι.isEmbedding.isInducing.isOpen_iff.mp hU
  have htW : t ∈ W := by
    have : t' ∈ ι ⁻¹' W := by rw [hWU]; exact ht'U
    simpa [ht'] using this
  obtain ⟨s, hsW, hsD⟩ := mem_closure_iff.mp (hDT htT) W hW htW
  obtain ⟨s', hs'⟩ : s ∈ Set.range ι := hrange ▸ hD hsD
  have hs'U : topologicalKrullDimAt (q.fiber (q s')) (q.asFiber s') ≤ n := by
    have : s' ∈ ι ⁻¹' W := by simpa [hs'] using hsW
    rw [hWU] at this
    exact this
  obtain ⟨T', hT'i, hT'c, hsT', hT'sub, hdT'⟩ := hDd s hsD
  obtain ⟨g, hg⟩ := QuasiSober.sober hT'i hT'c
  have hclg : closure {g} = T' := hg.def
  have hgT' : g ∈ T' := hclg ▸ subset_closure rfl
  obtain ⟨g'', hg''⟩ : g ∈ Set.range ι := hrange ▸ (hT'sub hgT').1
  have hdim : topologicalKrullDim T' =
      topologicalKrullDim (closure {g''} : Set I.subscheme) := by
    rw [← hclg, dim_closure_singleton gS g, dim_closure_singleton (ι ≫ gS) g'',
      DimUsc.trdegAt_comp gS ι g'', hg'']
  have hgs : g'' ⤳ s' := by
    rw [← ι.isEmbedding.isInducing.specializes_iff, hg'', hs']
    exact specializes_iff_mem_closure.mpr (hclg ▸ hsT')
  have hF : closure {g''} ⊆ q ⁻¹' {q s'} := by
    intro z hz
    have hgz : g'' ⤳ z := specializes_iff_mem_closure.mpr hz
    have h1 : ι z ∈ T' := by
      rw [← hclg, ← specializes_iff_mem_closure, ← hg'']
      exact hgz.map ι.continuous
    have h2 := (hT'sub h1).2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h2 ⊢
    rw [hqapp, hqapp, h2, hs']
  have hloc := DimUsc.dim_closure_le_topologicalKrullDimAt (ι ≫ gS) hgs hF rfl
  have hfib : topologicalKrullDimAt (q.fiber (q s')) (q.asFiber s') =
      topologicalKrullDimAt (q ⁻¹' {q s'}) ⟨s', rfl⟩ := by
    refine (topologicalKrullDimAt_eq_of_homeomorph (q.fiberHomeo (q s')) (q.asFiber s')).trans ?_
    congr 1
    exact Subtype.ext (q.fiberι_asFiber s')
  have hfinal : (((n + 1 : ℕ)) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    hdT'.trans (hdim ▸ hloc.trans (hfib ▸ hs'U))
  have : n + 1 ≤ n := by exact_mod_cast hfinal
  omega

end KLOS.Chow.N2

end
