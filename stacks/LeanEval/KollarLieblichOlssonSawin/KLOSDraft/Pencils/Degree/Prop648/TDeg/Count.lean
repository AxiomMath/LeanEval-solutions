module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Cover

set_option maxSynthPendingDepth 3

/-!
# `tDeg` equals the degree of `C → Γ` (book 6.2.4, 6.2.6)

For a curve `C = closure {c}` missing the base locus of a non-composite pencil `F` with parameter
curve `Γ`: `tDeg 𝒟 c = deg(g_c)` (`0` if `C` is contracted to a point).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

attribute [local instance] curveSch_isIntegral PencilCurve.isIntegral PencilCurve.isLocallyNoetherian
  PencilCurve.isNormal PencilCurve.isProper

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f] {F : PencilField f}

section Members

variable (hX : NPVar X k f) (hF : F.IsPencil f)

include hX hF

theorem pFibre_isClosed {y : CodimOne X} (hy : pVertical f F y) : IsClosed (pFibre f F y) := by
  rw [pFibre_eq_iUnion hX F hF hy]
  exact (finite_pComponents hX F hF hy).isClosed_biUnion fun _ _ => isClosed_closure

/-- Every `y'` in the member through `y` lies over the same place. -/
theorem closure_subset_pFibre {y y' : CodimOne X} (hy : pVertical f F y)
    (hy' : y' ∈ tMember f F y) : closure {y'.1} ⊆ pFibre f F y := by
  refine closure_minimal ?_ (pFibre_isClosed hX hF hy)
  rw [Set.singleton_subset_iff]
  show pRing f F y'.1 ≤ pRing f F y.1
  exact (hy'.2.1).le

theorem tSupp_tMember_subset {y : CodimOne X} (hy : pVertical f F y) :
    tSupp (tMember f F y) ⊆ pFibre f F y := by
  intro x hx
  simp only [tSupp, Set.mem_iUnion] at hx
  obtain ⟨y', hy', hx⟩ := hx
  exact closure_subset_pFibre hX hF hy hy' hx

theorem codimOne_notMem_pBase (y : CodimOne X) : y.1 ∉ pBase f F := fun h => by
  have := (isCodimTwo_pBase hX F hF).2 y.1 h
  have h1 : coheight y.1 = 1 := y.2
  rw [h1] at this
  exact absurd this (by decide)

theorem closure_subset_pFibre' {y y' : CodimOne X} (hy : pVertical f F y)
    (hy' : y' ∈ pComponents f F y) : closure {y'.1} ⊆ pFibre f F y := by
  refine closure_minimal ?_ (pFibre_isClosed hX hF hy)
  rw [Set.singleton_subset_iff]
  show pRing f F y'.1 ≤ pRing f F y.1
  exact (hy'.2).le

theorem comp_subset_tSupp {y : CodimOne X} (hy : pVertical f F y) :
    connectedComponentIn (pFibre f F y \ pBase f F) y.1 ⊆ tSupp (tMember f F y) := by
  intro z hz
  set G := pFibre f F y \ pBase f F with hG
  have hzG : z ∈ G := connectedComponentIn_subset _ _ hz
  have hzF := hzG.1
  rw [pFibre_eq_iUnion hX F hF hy] at hzF
  obtain ⟨y', hy', hzy'⟩ := Set.mem_iUnion₂.1 hzF
  have hA : closure {y'.1} \ pBase f F ⊆ G := fun w hw =>
    ⟨closure_subset_pFibre' hX hF hy hy' hw.1, hw.2⟩
  have hpre : _root_.IsPreconnected (closure {y'.1} \ pBase f F) :=
    (isPreconnected_singleton (x := y'.1)).subset_closure
      (Set.singleton_subset_iff.2 ⟨subset_closure rfl, codimOne_notMem_pBase hX hF y'⟩)
      (fun w hw => hw.1)
  have hzA : z ∈ closure {y'.1} \ pBase f F := ⟨hzy', hzG.2⟩
  have h1 : closure {y'.1} \ pBase f F ⊆ connectedComponentIn G z :=
    hpre.subset_connectedComponentIn hzA hA
  have hy'K : y'.1 ∈ connectedComponentIn G y.1 := by
    rw [connectedComponentIn_eq hz]
    exact h1 ⟨subset_closure rfl, codimOne_notMem_pBase hX hF y'⟩
  have hmem : y' ∈ tMember f F y :=
    ⟨hy'.1, hy'.2, (connectedComponentIn_eq hy'K).symm⟩
  exact Set.mem_iUnion₂.2 ⟨y', hmem, hzy'⟩

/-- If the curve `closure {c}` lies in the fibre of `y`, misses the base locus and meets the
member through `y`, it lies in the member. -/
theorem curve_subset_tSupp {y : CodimOne X} (hy : pVertical f F y) {c : X}
    (hcB : Disjoint (closure {c}) (pBase f F)) (hcF : closure {c} ⊆ pFibre f F y)
    (hne : (closure {c} ∩ tSupp (tMember f F y)).Nonempty) :
    closure {c} ⊆ tSupp (tMember f F y) := by
  obtain ⟨x, hxC, hxT⟩ := hne
  set G := pFibre f F y \ pBase f F with hG
  simp only [tSupp, Set.mem_iUnion] at hxT
  obtain ⟨y'', hy'', hxy''⟩ := hxT
  have hxG : x ∈ G := ⟨hcF hxC, Set.disjoint_left.1 hcB hxC⟩
  have hA : closure {y''.1} \ pBase f F ⊆ G := fun w hw =>
    ⟨closure_subset_pFibre hX hF hy hy'' hw.1, hw.2⟩
  have hpre : _root_.IsPreconnected (closure {y''.1} \ pBase f F) :=
    (isPreconnected_singleton (x := y''.1)).subset_closure
      (Set.singleton_subset_iff.2 ⟨subset_closure rfl, codimOne_notMem_pBase hX hF y''⟩)
      (fun w hw => hw.1)
  have h1 : closure {y''.1} \ pBase f F ⊆ connectedComponentIn G y''.1 :=
    hpre.subset_connectedComponentIn ⟨subset_closure rfl, codimOne_notMem_pBase hX hF y''⟩ hA
  have hxK : x ∈ connectedComponentIn G y.1 := by
    rw [← hy''.2.2]; exact h1 ⟨hxy'', Set.disjoint_left.1 hcB hxC⟩
  have hCG : closure {c} ⊆ G := fun w hw => ⟨hcF hw, Set.disjoint_left.1 hcB hw⟩
  have hCpre : _root_.IsPreconnected (closure {c}) := isIrreducible_singleton.closure.isConnected.isPreconnected
  have h2 : closure {c} ⊆ connectedComponentIn G x := hCpre.subset_connectedComponentIn hxC hCG
  rw [← connectedComponentIn_eq hxK] at h2
  exact h2.trans (comp_subset_tSupp hX hF hy)

end Members

section Curve

variable (P : PencilCurve f F) (c : X) (hc : IsCurvePt c)
  (hcB : Disjoint (closure {c}) (pBase f F))

theorem range_curveι' : Set.range (curveι c).base = closure {c} := by
  rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]

theorem curveι_injective' : Function.Injective (curveι c).base :=
  (curveι c).isClosedEmbedding.injective

/-- The points of the curve over a vertical `y` are the preimage of the place. -/
theorem curve_inter_pFibre (y : CodimOne X) (hy : pVertical f F y) :
    closure {c} ∩ pFibre f F y =
      (curveι c).base '' ((P.curveMap c hc hcB).base ⁻¹' {(P.pl y).1}) := by
  ext x
  constructor
  · rintro ⟨hxC, hxF⟩
    rw [← range_curveι'] at hxC
    obtain ⟨z, rfl⟩ := hxC
    exact ⟨z, (P.curveMap_fibre c hc hcB y hy z).1 hxF, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by rw [← range_curveι']; exact ⟨z, rfl⟩, (P.curveMap_fibre c hc hcB y hy z).2 hz⟩

/-- Contracted curves have `tDeg = 0`. -/
theorem tDeg_eq_zero_of_not_dominant (hX : NPVar X k f) (hF : F.IsPencil f)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F)
    (hdom : ¬ IsDominant (P.curveMap c hc hcB)) : tDeg 𝒟 c = 0 := by
  set g := P.curveMap c hc hcB with hg
  set t0 := g.base (genericPoint (curveSch c)) with ht0
  have htne : t0 ≠ genericPoint P.Γ := by
    intro h
    apply hdom
    rw [isDominant_iff, denseRange_iff_closure_range]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (genericPoint_spec P.Γ).def, ← h]
    exact closure_mono (Set.singleton_subset_iff.2 ⟨genericPoint (curveSch c), rfl⟩)
  have hcl : IsClosed ({t0} : Set P.Γ) := isClosed_of_ne_generic P.gΓ P.dim_eq t0 htne
  have hall : ∀ z : curveSch c, g.base z = t0 := by
    intro z
    have hz : z ∈ closure {genericPoint (curveSch c)} := by
      rw [(genericPoint_spec (curveSch c)).def]; trivial
    have h1 : g.base z ∈ closure {t0} :=
      map_mem_closure g.continuous hz (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact Set.mem_singleton _)
    rwa [hcl.closure_eq] at h1
  subst h𝒟
  refine le_antisymm (iSup₂_le fun D hD => ?_) zero_le
  have hD' : D ∈ {S | ∃ y : CodimOne X, pVertical f F y ∧ S = tMember f F y} := hD
  obtain ⟨y, hy, hDy⟩ := hD'
  rw [hDy]
  have hCT : closure {c} ∩ tSupp (tMember f F y) ⊆
      (curveι c).base '' ((P.curveMap c hc hcB).base ⁻¹' {(P.pl y).1}) := by
    rw [← curve_inter_pFibre P c hc hcB y hy]
    exact fun x hx => ⟨hx.1, tSupp_tMember_subset hX hF hy hx.2⟩
  by_cases hpl : (P.pl y).1 = t0
  · have hCF : closure {c} ⊆ pFibre f F y := by
      intro x hx
      rw [← range_curveι'] at hx
      obtain ⟨z, rfl⟩ := hx
      exact (P.curveMap_fibre c hc hcB y hy z).2 (by rw [← hg, hall z, hpl])
    by_cases hne : (closure {c} ∩ tSupp (tMember f F y)).Nonempty
    · have hsub := curve_subset_tSupp hX hF hy hcB hCF hne
      have hinf : ¬ (closure {c} ∩ tSupp (tMember f F y)).Finite := by
        intro hfin
        rw [Set.inter_eq_left.2 hsub] at hfin
        exact curve_infinite f c hc hfin
      refine le_of_eq ?_
      rw [if_neg hinf]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  · have : closure {c} ∩ tSupp (tMember f F y) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := hCT hx
      exact hpl (by rw [← Set.mem_singleton_iff.1 hz, ← hg, hall z])
    rw [this]; simp

/-- A closed point of a one-dimensional integral scheme has coheight `1`. -/
theorem coheight_eq_one_of_isClosed {Γ : Scheme.{u}} [IsIntegral Γ] (gΓ : Γ ⟶ Spec (.of k))
    [LocallyOfFiniteType gΓ] (hdim : topologicalKrullDim Γ = 1) (t : Γ)
    (ht : IsClosed ({t} : Set Γ)) : coheight t = 1 := by
  have hsum := KLOS.height_add_coheight_eq (f := gΓ) t
  have h0 : Order.height t = 0 := by
    rw [Order.height_eq_zero]
    intro s hs
    have : t ⤳ s := hs
    exact (ht.closure_eq ▸ specializes_iff_mem_closure.1 this : s ∈ ({t} : Set Γ)) |>
      fun h => (Set.mem_singleton_iff.1 h) ▸ le_rfl
  rw [hdim, h0] at hsum
  have h2 : ((1 : ℕ∞) : WithBot ℕ∞) = ((0 + Order.coheight t : ℕ∞) : WithBot ℕ∞) := by
    rw [WithBot.coe_add]; simpa using hsum
  simpa using (WithBot.coe_injective h2).symm

/-- Dominant curves: `tDeg = [K(C):K(Γ)]`. -/
theorem tDeg_eq_degreeOver_of_dominant (hX : NPVar X k f) (hF : F.IsPencil f)
    (hFc : F.IsRelClosed f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F)
    (hdom : IsDominant (P.curveMap c hc hcB)) :
    haveI := P.lft_curveMap c hc hcB
    tDeg 𝒟 c = (degreeOver (P.curveMap c hc hcB) : ℕ∞) := by
  haveI := P.lft_curveMap c hc hcB
  haveI := P.isProper_curveMap c hc hcB
  haveI : IsProper (curveι c ≫ f) := inferInstance
  set g := P.curveMap c hc hcB with hg
  have hgcomp : g ≫ P.gΓ = curveι c ≫ f := P.curveMap_comp c hc hcB
  have hCdim := topologicalKrullDim_curveSch' c hc
  obtain ⟨hLQF, hfinfib⟩ := fibre_finite_of_dominant (curveι c ≫ f) P.gΓ g hgcomp hCdim P.dim_eq
  haveI := hLQF
  have hgen : g.base (genericPoint (curveSch c)) = genericPoint P.Γ :=
    Stacks.Divisors.base_genericPoint_of_isDominant g
  haveI : IsSeparated g := IsSeparated.of_comp (f := g) (g := P.gΓ) 
  haveI : QuasiCompact g := inferInstance
  haveI : CharZero k := hX.charZero
  have hfd : fieldDeg g hgen = degreeOver g := fieldDeg_eq_degreeOver g hgen
  have hmember : ∀ D ∈ 𝒟, ∃ y, pVertical f F y ∧ D = tMember f F y := by
    intro D hD
    subst h𝒟
    obtain ⟨y, hy, h⟩ := (show D ∈ {S | ∃ y : CodimOne X, pVertical f F y ∧ S = tMember f F y} from hD)
    exact ⟨y, hy, h⟩
  have hclosedpl : ∀ y : CodimOne X, IsClosed ({(P.pl y).1} : Set P.Γ) := fun y =>
    isClosed_of_coheight_eq_one P.gΓ P.dim_eq _ (P.pl y).2
  apply le_antisymm
  · -- upper bound
    refine iSup₂_le fun D hD => ?_
    obtain ⟨y, hy, rfl⟩ := hmember D hD
    split_ifs with hfin
    · have hCT : closure {c} ∩ tSupp (tMember f F y) ⊆
          (curveι c).base '' (g.base ⁻¹' {(P.pl y).1}) := by
        rw [← curve_inter_pFibre P c hc hcB y hy]
        exact fun x hx => ⟨hx.1, tSupp_tMember_subset hX hF hy hx.2⟩
      have hS := hfinfib _ (hclosedpl y)
      calc (closure {c} ∩ tSupp (tMember f F y)).encard
          ≤ ((curveι c).base '' (g.base ⁻¹' {(P.pl y).1})).encard := Set.encard_le_encard hCT
        _ ≤ (g.base ⁻¹' {(P.pl y).1}).encard := Set.encard_image_le _ _
        _ = ((g.base ⁻¹' {(P.pl y).1}).ncard : ℕ∞) := (hS.cast_ncard_eq).symm
        _ ≤ (degreeOver g : ℕ∞) := by
          rw [← hfd]; exact_mod_cast Split.ncard_fibre_le_fieldDeg hgen _
    · exact zero_le
  · -- lower bound
    have hbad : {t : P.Γ | ∃ y : CodimOne X, pVertical f F y ∧ (P.pl y).1 = t ∧
        ¬ (pComponents f F y).Subsingleton}.Finite := by
      have := (finite_reducible hX F hF hFc).image (fun y : CodimOne X => (P.pl y).1)
      refine this.subset ?_
      rintro t ⟨y, hy, rfl, hns⟩
      exact ⟨y, ⟨hy, hns⟩, rfl⟩
    set S : Set P.Γ := {t : P.Γ | ∃ y : CodimOne X, pVertical f F y ∧ (P.pl y).1 = t ∧
        ¬ (pComponents f F y).Subsingleton} with hS
    have hScl : IsClosed S := by
      have : S = ⋃ t ∈ S, ({t} : Set P.Γ) := by simp
      rw [this]
      exact hbad.isClosed_biUnion fun t ht => by
        obtain ⟨y, -, rfl, -⟩ := ht
        exact hclosedpl y
    let W : P.Γ.Opens := ⟨Sᶜ, hScl.isOpen_compl⟩
    have hgenmax : coheight (genericPoint P.Γ) = 0 := by
      rw [Order.coheight_eq_zero]
      intro b hb
      exact (genericPoint_spec P.Γ).specializes (Set.mem_univ b)
    have hWne : (W : Set P.Γ).Nonempty := by
      refine ⟨genericPoint P.Γ, ?_⟩
      show genericPoint P.Γ ∉ S
      intro h
      obtain ⟨y, -, hyeq, -⟩ := h
      have h1 : coheight (P.pl y).1 = 1 := (P.pl y).2
      rw [hyeq, hgenmax] at h1
      exact absurd h1 (by decide)
    haveI : LocallyOfFiniteType (g ≫ P.gΓ) := by rw [hgcomp]; infer_instance
    haveI : Nontrivial P.Γ := by
      obtain ⟨y1, hy1⟩ := KLOS.Pcore.exists_vertical hX F hF
      refine ⟨⟨(P.pl y1).1, genericPoint P.Γ, fun h => ?_⟩⟩
      have h1 : coheight (P.pl y1).1 = 1 := (P.pl y1).2
      rw [h, hgenmax] at h1
      exact absurd h1 (by decide)
    obtain ⟨t0, ht0W, ht0cl, -, hfin0, hcard0⟩ :=
      Split.exists_split_point (fX := P.gΓ) (fY := g ≫ P.gΓ) (π := g) rfl hgen W hWne
    have hco : coheight t0 = 1 := coheight_eq_one_of_isClosed P.gΓ P.dim_eq t0 ht0cl
    obtain ⟨y0, hy0, hpl0⟩ := P.pl_surj ⟨t0, hco⟩
    have hsub : (pComponents f F y0).Subsingleton := by
      by_contra h
      exact ht0W ⟨y0, hy0, by rw [hpl0], h⟩
    have hD0 : tMember f F y0 ∈ 𝒟 := by subst h𝒟; exact ⟨y0, hy0, rfl⟩
    have hmem0 : y0 ∈ pComponents f F y0 := ⟨hy0, rfl⟩
    have hM : tMember f F y0 = {y0} := by
      ext y'
      constructor
      · intro h
        exact hsub ⟨h.1, h.2.1⟩ hmem0
      · intro h
        rw [Set.mem_singleton_iff.1 h]
        exact ⟨hy0, rfl, rfl⟩
    have hFib : pFibre f F y0 = closure {y0.1} := by
      rw [pFibre_eq_iUnion hX F hF hy0]
      have : pComponents f F y0 = {y0} :=
        Set.Subset.antisymm (fun y' h => hsub h hmem0) (by simpa using hmem0)
      rw [this]; simp
    have hT : tSupp (tMember f F y0) = pFibre f F y0 := by
      rw [hM, hFib]; simp [tSupp]
    have hfibre : closure {c} ∩ tSupp (tMember f F y0) =
        (curveι c).base '' (g.base ⁻¹' {t0}) := by
      rw [hT, curve_inter_pFibre P c hc hcB y0 hy0, hpl0]
    have hfinite : (closure {c} ∩ tSupp (tMember f F y0)).Finite := by
      rw [hfibre]; exact hfin0.image _
    refine le_iSup₂_of_le (tMember f F y0) hD0 ?_
    rw [if_pos hfinite, hfibre, (curveι_injective' c).injOn.encard_image, hfin0.cast_ncard_eq.symm,
      hcard0, hfd]

end Curve

/-- **`tDeg` is the degree of `C → Γ`** (book 6.2.6; the maximal number of points of `C` in a
member is the maximal fibre cardinality of `g_c`, i.e. `[K(C):K(Γ)]` by 6.2.4
`fieldDeg_eq_iSup_card`). -/
theorem tDeg_eq_degC (hX : NPVar X k f) (hF : F.IsPencil f) (hFc : F.IsRelClosed f)
    (P : PencilCurve f F) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F)
    (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F)) :
    tDeg 𝒟 c = (P.degC c hc hcB : ℕ∞) := by
  by_cases hdom : IsDominant (P.curveMap c hc hcB)
  · rw [P.degC_of_dominant c hc hcB hdom]
    exact tDeg_eq_degreeOver_of_dominant P c hc hcB hX hF hFc 𝒟 h𝒟 hdom
  · rw [P.degC_of_not_dominant c hc hcB hdom, Nat.cast_zero]
    exact tDeg_eq_zero_of_not_dominant P c hc hcB hX hF 𝒟 h𝒟 hdom

end KLOS.P648.TDeg

end
