module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.KrullLower.Sets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Restrict
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeEffectiveCartierDivisorDimension
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base

set_option maxSynthPendingDepth 3

/-!
# Krull's principal ideal theorem, key step
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow TopologicalSpace

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

theorem coe_support_sup (I J : Y.IdealSheafData) :
    ((I ⊔ J).support : Set Y) = (I.support : Set Y) ∩ J.support := by
  rw [Scheme.IdealSheafData.support_sup]; rfl

/-- The closure of the image of the generic point of a component is the image of the component. -/
theorem key_dim_closure (Z : Y.IdealSheafData) {m : ℕ} (hZ : IsEquidimOfDim Z.subscheme m)
    (d : Z.subscheme) :
    ∃ y : Y, (Z.subschemeι d) ∈ closure ({y} : Set Y) ∧ y ∈ (Z.support : Set Y) ∧
      topologicalKrullDim (closure ({y} : Set Y)) = (m : WithBot ℕ∞) := by
  obtain ⟨D, hD, hdD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({d} : Set Z.subscheme) isIrreducible_singleton
  have hDcl : IsClosed D := isClosed_of_mem_irreducibleComponents D hD
  obtain ⟨δ, hδ⟩ := QuasiSober.sober hD.1 hDcl
  refine ⟨Z.subschemeι δ, ?_, ?_, ?_⟩
  · have : d ∈ closure ({δ} : Set Z.subscheme) := by
      rw [hδ]; exact hdD rfl
    have h2 := Z.subschemeι.isClosedEmbedding.closure_image_eq ({δ} : Set Z.subscheme)
    rw [Set.image_singleton] at h2
    rw [h2]
    exact ⟨d, this, rfl⟩
  · rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨δ, rfl⟩
  · have h2 := Z.subschemeι.isClosedEmbedding.closure_image_eq ({δ} : Set Z.subscheme)
    rw [Set.image_singleton] at h2
    rw [h2, hδ]
    rw [← hZ D hD]
    exact (Z.subschemeι.isClosedEmbedding.homeomorphImage D).isHomeomorph.topologicalKrullDim_eq.symm


theorem dim_eq_of_range_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {Q : A → B}
    (hQ : Topology.IsEmbedding Q) {T : Set B} (h : Set.range Q = T) :
    topologicalKrullDim A = topologicalKrullDim T :=
  (hQ.toHomeomorph.trans (Homeomorph.setCongr h)).isHomeomorph.topologicalKrullDim_eq

include g

theorem key_main (Z : Y.IdealSheafData) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L]
    (s : Γ(L, ⊤)) {m : ℕ} (hZ : IsEquidimOfDim Z.subscheme m)
    (F : Set Y) (hF : IsIrreducible F)
    (hFS : F ⊆ ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y))
    (hmax : ∀ G : Set Y, IsIrreducible G → G ⊆ ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) →
      F ⊆ G → G ⊆ F) :
    ((m - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim F := by
  have hSeq := coe_support_sup Z (zeroSchemeOfSection Y L s)
  have hFcl : IsClosed F := by
    have hcl : IsClosed ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) :=
      (Z ⊔ zeroSchemeOfSection Y L s).support.isClosed
    have := hmax (closure F) hF.closure (closure_minimal hFS hcl) subset_closure
    exact closure_subset_iff_isClosed.1 this
  obtain ⟨x, hx⟩ := QuasiSober.sober hF hFcl
  have hxF : x ∈ F := by rw [← hx]; exact subset_closure rfl
  have hxZ : x ∈ (Z.support : Set Y) := by
    have := hFS hxF; rw [hSeq] at this; exact this.1
  have hxs : x ∈ ((zeroSchemeOfSection Y L s).support : Set Y) := by
    have := hFS hxF; rw [hSeq] at this; exact this.2
  obtain ⟨d, hd⟩ : x ∈ Set.range Z.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hxZ
  obtain ⟨y, hy1, hy2, hy3⟩ := key_dim_closure Z hZ d
  rw [hd] at hy1
  have hclZ : closure {y} ⊆ (Z.support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.2 hy2) Z.support.isClosed
  have hFy : F ⊆ closure {y} := by
    rw [← hx]; exact closure_minimal (Set.singleton_subset_iff.2 hy1) isClosed_closure
  have hWint := Stacks.Chow.isIntegral_integralComponentAt y
  have hWsupp : ((Stacks.Chow.integralComponentAt y).support : Set Y) = closure {y} :=
    Stacks.Chow.coe_support_integralComponentAt y
  by_cases hle : zeroSchemeOfSection Y L s ≤ Stacks.Chow.integralComponentAt y
  · have h1 : ((zeroSchemeOfSection Y L s).support : Set Y) ⊇ closure {y} := by
      rw [← hWsupp]; exact Scheme.IdealSheafData.support_antitone hle
    have hsub : closure {y} ⊆ ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) := by
      rw [hSeq]; exact fun z hz => ⟨hclZ hz, h1 hz⟩
    have := hmax _ (isIrreducible_singleton.closure) hsub hFy
    have hFeq : F = closure {y} := Set.Subset.antisymm hFy this
    rw [hFeq, hy3]
    exact_mod_cast Nat.sub_le m 1
  · set W := Stacks.Chow.integralComponentAt y with hWdef
    have : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L :=
      ‹Stacks.Ample.IsInvertibleModule Y L›
    have hzs := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme Y L s
    have hle' : ¬ Stacks.Divisors.zeroScheme Y L s ≤ W := by rw [← hzs]; exact hle
    have hDc := Stacks.Divisors.isEffectiveCartierDivisor_comap_zeroScheme_of_isIntegral L s W
      hWint hle'
    set Dc := (Stacks.Divisors.zeroScheme Y L s).comap W.subschemeι with hDcdef
    have hWrange : Set.range W.subschemeι = closure {y} := by
      rw [Scheme.IdealSheafData.range_subschemeι, hWsupp]
    have hWdim : topologicalKrullDim W.subscheme = (m : WithBot ℕ∞) := by
      rw [dim_eq_of_range_eq (IsClosedImmersion.isClosedEmbedding W.subschemeι).isEmbedding
        hWrange, hy3]
    obtain ⟨w, hw⟩ : x ∈ Set.range W.subschemeι := by rw [hWrange]; exact hy1
    have hwDc : w ∈ (Dc.support : Set W.subscheme) := by
      rw [hDcdef, Scheme.IdealSheafData.support_comap]
      show W.subschemeι w ∈ ((Stacks.Divisors.zeroScheme Y L s).support : Set Y)
      rw [hw, ← hzs]; exact hxs
    have hDne : Nonempty Dc.subscheme := by
      obtain ⟨v, hv⟩ : w ∈ Set.range Dc.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]; exact hwDc
      exact ⟨v⟩
    have : JacobsonSpace (fieldChowSituation K).S :=
      inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of K)))
    have hdrop := Stacks.Chow.topologicalKrullDim_irreducibleComponents_of_isEffectiveCartierDivisor
      (fieldChowSituation K) (fun t _ => Stacks.Chow.fieldChowSituation_dimensionFunction K t)
      (X := W.subscheme) (W.subschemeι ≫ g) m
      (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) hWdim Dc hDc hDne
    set Q : Dc.subscheme ⟶ Y := Dc.subschemeι ≫ W.subschemeι with hQdef
    have hQrange : Set.range Q = ((zeroSchemeOfSection Y L s).support : Set Y) ∩ closure {y} := by
      have hc : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C),
          Set.range ⇑(a ≫ b) = ⇑b '' Set.range ⇑a := by
        intro A B C a b
        rw [← Set.range_comp]
        rfl
      have hsc : (Dc.support : Set W.subscheme) =
          W.subschemeι ⁻¹' ((zeroSchemeOfSection Y L s).support : Set Y) := by
        rw [hDcdef, Scheme.IdealSheafData.support_comap, hzs]; rfl
      rw [hQdef, hc, Scheme.IdealSheafData.range_subschemeι, hsc,
        Set.image_preimage_eq_inter_range, hWrange]
    have hQemb : Topology.IsEmbedding Q := (IsClosedImmersion.isClosedEmbedding Q).isEmbedding
    have hQS : Set.range Q ⊆ ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) := by
      rw [hQrange, hSeq]; exact fun z hz => ⟨hclZ hz.2, hz.1⟩
    obtain ⟨C', hC', hdim⟩ := exists_comp_of_embedding_maximal hQemb hF
      (fun z hz => by rw [hQrange]; exact ⟨(by have := hFS hz; rw [hSeq] at this; exact this.2),
        hFy hz⟩)
      (fun G hG hGR hFG => hmax G hG (hGR.trans hQS) hFG)
    rw [← hdim, hdrop.1 C' hC']

end KLOS.Bertini.Conn
