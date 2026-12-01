module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDetectLocal

set_option maxSynthPendingDepth 3

/-!
# Restriction of divisors to a Lefschetz-good surface: linearity, positivity, Krull
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order IsLocalRing

universe u

namespace KLOS.Lsim.CiR

section FinPts

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]

theorem isGenericPoint_component (S : Set Y) (hS : IsClosed S) (hξ : genericPoint Y ∉ S)
    (w : CodimOne Y) (hw : w.1 ∈ S) :
    IsGenericPoint w.1 (Subtype.val '' irreducibleComponent (⟨w.1, hw⟩ : S)) := by
  have hirr : IsIrreducible (Subtype.val '' irreducibleComponent (⟨w.1, hw⟩ : S)) :=
    isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn
  have hcl : IsClosed (Subtype.val '' irreducibleComponent (⟨w.1, hw⟩ : S)) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr hcl
  have hwZ : w.1 ∈ Subtype.val '' irreducibleComponent (⟨w.1, hw⟩ : S) :=
    ⟨⟨w.1, hw⟩, mem_irreducibleComponent, rfl⟩
  have hηS : η ∈ S := by
    obtain ⟨z, -, hz⟩ := hη.mem
    exact hz ▸ z.2
  have hsp : η ⤳ w.1 := by
    rw [specializes_iff_mem_closure, hη.def]; exact hwZ
  have hηξ : η ≠ genericPoint Y := fun h => hξ (h ▸ hηS)
  have : η = w.1 := by
    by_contra hne
    exact coheight_ne_one_of_between hsp hne hηξ w.2
  exact this ▸ hη

/-- A proper closed subset of a noetherian integral scheme contains only finitely many points of
codimension one. -/
theorem finite_codimOne_mem_closed (S : Set Y) (hS : IsClosed S) (hξ : genericPoint Y ∉ S) :
    {w : CodimOne Y | w.1 ∈ S}.Finite := by
  classical
  haveI : IsNoetherian Y := {}
  haveI : TopologicalSpace.NoetherianSpace Y := inferInstance
  haveI : TopologicalSpace.NoetherianSpace S := inferInstance
  let φ : CodimOne Y → Set S := fun w =>
    if hw : w.1 ∈ S then irreducibleComponent (⟨w.1, hw⟩ : S) else ∅
  refine Set.Finite.of_injOn (f := φ) (t := irreducibleComponents S) ?_ ?_
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := S))
  · intro w hw
    simp only [φ, dif_pos (show w.1 ∈ S from hw)]
    exact irreducibleComponent_mem_irreducibleComponents _
  · intro w hw w' hw' h
    have h1 := isGenericPoint_component S hS hξ w hw
    have h2 := isGenericPoint_component S hS hξ w' hw'
    simp only [φ, dif_pos (show w.1 ∈ S from hw), dif_pos (show w'.1 ∈ S from hw')] at h
    have h3 : IsGenericPoint w.1 (Subtype.val '' irreducibleComponent (⟨w'.1, hw'⟩ : S)) := by
      rw [← h]; exact h1
    exact Subtype.ext (h3.eq h2)

end FinPts

section Restr

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] [IsNormal Zs]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]

theorem vz_nonneg (D : Div X) (hD : ∀ y, 0 ≤ D y) (w : CodimOne Zs)
    {g : X.presheaf.stalk (ι (genericPoint Zs))} (hg : IsLocEq ι D w.1 g) : 0 ≤ vz ι w.1 g := by
  obtain ⟨h, hh⟩ := exists_lift ι w.1 g hg.1.ne_zero fun y hy => by rw [hg.2 y hy]; exact hD y
  have hne : (ι.stalkMap w.1).hom h ≠ 0 := by
    intro h0
    apply img_ne_zero ι hg.1
    rw [← hh, img_spec, h0, map_zero]
  unfold vz
  rw [← hh, img_spec]
  exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord w.2 (stf_ne_zero hne)).1 ⟨_, rfl⟩

theorem exists_locEq_zsmul (w : CodimOne Zs) {D : Div X} {g : X.presheaf.stalk (ι (genericPoint Zs))}
    (h : IsLocEq ι D w.1 g) (z : ℤ) :
    ∃ g', IsLocEq ι (z • D) w.1 g' ∧ vz ι w.1 g' = z * vz ι w.1 g := by
  obtain ⟨u, rfl⟩ := h.1
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · refine ⟨(↑u : X.presheaf.stalk (ι (genericPoint Zs))) ^ m, ?_, ?_⟩
    · rw [natCast_zsmul]; exact h.pow ι m
    · rw [vz_pow ι w u.isUnit]
  · refine ⟨(↑u⁻¹ : X.presheaf.stalk (ι (genericPoint Zs))) ^ m, ?_, ?_⟩
    · have := (h.inv ι).pow ι m
      rw [neg_zsmul, natCast_zsmul, ← smul_neg]; exact this
    · rw [vz_pow ι w u⁻¹.isUnit, vz_inv ι w u]; ring

theorem restrictDiv_comb (D1 D2 : Div X) (a b : ℤ) (w : CodimOne Zs)
    {g1 g2 : X.presheaf.stalk (ι (genericPoint Zs))} (h1 : IsLocEq ι D1 w.1 g1)
    (h2 : IsLocEq ι D2 w.1 g2) :
    restrictDiv ι (a • D1 + b • D2) w = a * restrictDiv ι D1 w + b * restrictDiv ι D2 w := by
  obtain ⟨g1', hg1', hv1⟩ := exists_locEq_zsmul ι w h1 a
  obtain ⟨g2', hg2', hv2⟩ := exists_locEq_zsmul ι w h2 b
  rw [restrictDiv_eq ι _ w (hg1'.mul ι hg2'), vz_mul ι w hg1'.1 hg2'.1, hv1, hv2,
    restrictDiv_eq ι _ w h1, restrictDiv_eq ι _ w h2]

theorem restrictDiv_isFin [CompactSpace Zs] (D : Div X) (hDfin : D.IsFin)
    (hξ : ι (genericPoint Zs) ∉ D.supp) : (restrictDiv ι D).IsFin := by
  have hsub : Function.support (restrictDiv ι D) ⊆
      ⋃ y ∈ hDfin.toFinset, {w : CodimOne Zs | w.1 ∈ ι ⁻¹' closure {y.1}} := by
    intro w hw
    by_contra hcon
    apply hw
    apply restrictDiv_eq_zero_of_not_mem ι D w
    intro hmem
    obtain ⟨y, hy, hyc⟩ := (mem_supp_iff D _).1 hmem
    apply hcon
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_preimage]
    exact ⟨y, hDfin.mem_toFinset.2 hy, hyc⟩
  refine Set.Finite.subset (Set.Finite.biUnion hDfin.toFinset.finite_toSet fun y hy => ?_) hsub
  refine finite_codimOne_mem_closed _ (isClosed_closure.preimage ι.continuous) ?_
  intro hmem
  exact hξ ((mem_supp_iff D _).2 ⟨y, (hDfin.mem_toFinset.1 hy), hmem⟩)

/-- **Krull step.**  If `X` is regular at `ι t` and `ι t ∈ Supp D` for an effective `D` missing `ξ`,
then `D|_{Zs}` has a positive coefficient at a codimension-one point `w` with `t ∈ closure {w}`. -/
theorem exists_pos_through (D : Div X) (hD : ∀ y, 0 ≤ D y) (hDfin : D.IsFin)
    (hξ : ι (genericPoint Zs) ∉ D.supp) (t : Zs)
    (htreg : IsRegularLocalRing (X.presheaf.stalk (ι t))) (hmem : ι t ∈ D.supp) :
    ∃ w : CodimOne Zs, t ∈ closure {w.1} ∧ 0 < restrictDiv ι D w := by
  obtain ⟨f, hf0, hf⟩ := KLOS.NCP.isCartierAt_of_isRegPt' (x := ι t) htreg hDfin
  obtain ⟨g, hgu, hgf⟩ := exists_unit_of_orders ι D hξ t f hf0 hf
  obtain ⟨h, hh⟩ := exists_lift ι t g hgu.ne_zero fun y hy => by rw [hgf, hf y hy]; exact hD y
  obtain ⟨y₀, hy₀ne, hy₀⟩ := (mem_supp_iff D _).1 hmem
  have hpos : 0 < D y₀ := lt_of_le_of_ne (hD y₀) (Ne.symm hy₀ne)
  have hnu : ¬ IsUnit h := by
    intro hu
    have h0 := ord_unit_eq_zero (ι t) h hu y₀ hy₀
    have h1 : stalkToFunctionField (ι t) h = stalkToFunctionField _ g := by
      rw [← hh, stf_specializes]
    rw [h1, hgf, hf y₀ hy₀] at h0
    omega
  set a := (ι.stalkMap t).hom h with ha
  have hane : a ≠ 0 := by
    intro h0
    apply img_ne_zero ι hgu
    rw [← hh, img_spec, ← ha, h0, map_zero]
  have hna : ¬ IsUnit a := fun hu => hnu (isUnit_of_map_unit _ _ hu)
  obtain ⟨w', hw', hcw, hnu'⟩ := exists_codimOne_of_nonunit hane hna
  let w : CodimOne Zs := ⟨w', hcw⟩
  refine ⟨w, specializes_iff_mem_closure.1 hw', ?_⟩
  have hιw : ι w' ⤳ ι t := hw'.map ι.continuous
  have hl : IsLocEq ι D w' g := ⟨hgu, fun y hy => by
    rw [hgf]
    exact hf y (specializes_iff_mem_closure.1
      ((specializes_iff_mem_closure.2 hy).trans hιw))⟩
  rw [restrictDiv_eq ι D w hl]
  have hh1 : X.presheaf.stalkSpecializes (ξ_specializes ι w')
      (X.presheaf.stalkSpecializes hιw h) = g := by
    rw [← hh, ← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hane' : KLOS.NCP.phi hw' a ≠ 0 := fun h0 =>
    hane (KLOS.NCP.phi_injective hw' (by rw [h0, map_zero]))
  unfold vz
  rw [← hh1, img_spec]
  have e : (ι.stalkMap w').hom (X.presheaf.stalkSpecializes hιw h) = KLOS.NCP.phi hw' a := by
    have := Scheme.Hom.stalkSpecializes_stalkMap ι w' t hw'
    exact congrArg (fun f => f.hom h) this
  rw [e]
  exact ord_stalk_pos hcw hane' hnu'

end Restr

end KLOS.Lsim.CiR

end
