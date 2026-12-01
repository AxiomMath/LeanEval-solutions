module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDetectRestr

set_option maxSynthPendingDepth 3

/-!
# Transitivity of `LefschetzGoodAux` (proof of `KLOS.Ji.lefschetzGoodAux_comp`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim.CiR

universe u

namespace KLOS.Ji.Comp

variable {X Z₁ Z₂ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Z₁] [IsLocallyNoetherian Z₁] [IsIntegral Z₂] [IsLocallyNoetherian Z₂]
  (ι₁ : Z₁ ⟶ X) (ι₂ : Z₂ ⟶ Z₁) [IsClosedImmersion ι₁] [IsClosedImmersion ι₂]

/-- `restrictDiv` is compatible with composition, for `w` at which `D` has a local equation. -/
theorem restrictDiv_comp_eq [IsNormal Z₁] [IsNormal Z₂] (D : Div X)
    (hξ : ι₁ (ι₂ (genericPoint Z₂)) ∉ D.supp)
    (hC : ∀ w : CodimOne Z₂, IsCartierAt D (ι₁ (ι₂ w.1))) :
    restrictDiv ι₂ (restrictDiv ι₁ D) = restrictDiv (ι₂ ≫ ι₁) D := by
  funext w
  obtain ⟨g, hg⟩ := exists_locEq (ι₂ ≫ ι₁) D hξ w.1 (hC w)
  rw [restrictDiv_eq (ι₂ ≫ ι₁) D w hg]
  set g' : Z₁.presheaf.stalk (ι₂ (genericPoint Z₂)) := (ι₁.stalkMap (ι₂ (genericPoint Z₂))).hom g
    with hg'
  have hloc : IsLocEq ι₂ (restrictDiv ι₁ D) w.1 g' := by
    refine ⟨hg.1.map _, fun y hy => ?_⟩
    set g₁ : X.presheaf.stalk (ι₁ (genericPoint Z₁)) :=
      X.presheaf.stalkSpecializes (ξ_specializes ι₁ (ι₂ (genericPoint Z₂))) g with hg₁
    have hl1 : IsLocEq ι₁ D y.1 g₁ := by
      refine ⟨hg.1.map _, fun y' hy' => ?_⟩
      refine (congrArg (fun f => X.ord f y'.1)
        (stf_specializes (ξ_specializes ι₁ (ι₂ (genericPoint Z₂))) g)).trans (hg.2 y' ?_)
      have h1 : ι₁ (ι₂ w.1) ∈ closure {ι₁ y.1} :=
        (specializes_iff_mem_closure.1 ((specializes_iff_mem_closure.2 hy).map ι₁.continuous))
      exact closure_minimal (by simpa using hy') isClosed_closure h1
    rw [restrictDiv_eq ι₁ D y hl1]
    unfold vz
    rw [hg₁]
    exact congrArg (fun f => Z₁.ord f y.1) (img_spec ι₁ (ι₂ (genericPoint Z₂)) g).symm
  rw [restrictDiv_eq ι₂ _ w hloc]
  unfold vz
  rw [hg', Scheme.Hom.stalkMap_comp]
  rfl

theorem restrictDiv_nsmul [IsNormal Z₁] (D : Div X) (m : ℕ)
    (hC : ∀ w : CodimOne Z₁, IsCartierAt D (ι₁ w.1))
    (hξ : ι₁ (genericPoint Z₁) ∉ D.supp) :
    restrictDiv ι₁ (m • D) = m • restrictDiv ι₁ D := by
  funext w
  obtain ⟨g, hg⟩ := exists_locEq ι₁ D hξ w.1 (hC w)
  obtain ⟨g', hg', hv⟩ := exists_locEq_zsmul ι₁ w hg (m : ℤ)
  rw [natCast_zsmul] at hg'
  rw [restrictDiv_eq ι₁ _ w hg', hv, Pi.smul_apply, restrictDiv_eq ι₁ D w hg]
  simp

theorem mem_supp_of_ξ {D : Div X} (hξ : ι₁ (ι₂ (genericPoint Z₂)) ∉ D.supp) :
    ι₁ (genericPoint Z₁) ∉ D.supp := fun h => by
  obtain ⟨y, hy, hyc⟩ := (mem_supp_iff D _).1 h
  exact hξ ((mem_supp_iff D _).2 ⟨y, hy, mem_closure_of_mem_closure_ξ ι₁ hyc⟩)

/-- **Transitivity of Lefschetz-goodness** (with `X` normal and `Z₁` quasi-compact). -/
theorem lefschetzGoodAux_comp_aux [CompactSpace Z₁]
    (hreg : ∀ w : CodimOne Z₂, IsRegularLocalRing (X.presheaf.stalk (ι₁ (ι₂ w.1))))
    (h₁ : LefschetzGoodAux ι₁) (h₂ : LefschetzGoodAux ι₂) :
    LefschetzGoodAux (ι₂ ≫ ι₁) := by
  haveI : IsNormal Z₁ := isNormal_of_isNormalScheme h₁.1
  haveI : IsNormal Z₂ := isNormal_of_isNormalScheme h₂.1
  refine ⟨isNormalScheme_of_isNormal Z₂, fun D hfin hξ => ?_⟩
  have hξ₁ : ι₁ (genericPoint Z₁) ∉ D.supp := mem_supp_of_ξ ι₁ ι₂ hξ
  have hC : ∀ w : CodimOne Z₂, IsCartierAt D (ι₁ (ι₂ w.1)) := fun w =>
    NCP.isCartierAt_of_isRegPt' (hreg w) hfin
  refine ⟨hC, fun hP => ?_⟩
  have hD₁fin : (restrictDiv ι₁ D).IsFin := restrictDiv_isFin ι₁ D hfin hξ₁
  have hξ₂ : ι₂ (genericPoint Z₂) ∉ (restrictDiv ι₁ D).supp := fun h => by
    obtain ⟨y, hy, hyc⟩ := (mem_supp_iff _ _).1 h
    have h0 : ι₁ y.1 ∈ D.supp := by
      by_contra hn
      exact hy (restrictDiv_eq_zero_of_not_mem ι₁ D y hn)
    obtain ⟨y', hy', hyc'⟩ := (mem_supp_iff D _).1 h0
    apply hξ ((mem_supp_iff D _).2 ⟨y', hy', ?_⟩)
    have h1 : ι₁ (ι₂ (genericPoint Z₂)) ∈ closure {ι₁ y.1} :=
      specializes_iff_mem_closure.1 ((specializes_iff_mem_closure.2 hyc).map ι₁.continuous)
    exact closure_minimal (by simpa using hyc') isClosed_closure h1
  have heq := restrictDiv_comp_eq ι₁ ι₂ D hξ hC
  obtain ⟨hC₂, hP₂⟩ := h₂.2 _ hD₁fin hξ₂
  obtain ⟨m, hm, hPm⟩ := hP₂ (heq ▸ hP)
  obtain ⟨hC₁, -⟩ := h₁.2 D hfin hξ₁
  have hmfin : (m • D).IsFin := hfin.subset (fun y hy => by
    simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hy ⊢
    exact fun h0 => hy (by simp [h0]))
  have hξm : ι₁ (genericPoint Z₁) ∉ (m • D).supp := fun h => by
    obtain ⟨y, hy, hyc⟩ := (mem_supp_iff _ _).1 h
    refine hξ₁ ((mem_supp_iff D _).2 ⟨y, fun h0 => hy ?_, hyc⟩)
    simp [h0]
  obtain ⟨m', hm', hPm'⟩ := (h₁.2 (m • D) hmfin hξm).2
    (by rw [restrictDiv_nsmul ι₁ D m hC₁ hξ₁]; exact hPm)
  exact ⟨m' * m, Nat.mul_pos hm' hm, by rw [mul_smul]; exact hPm'⟩

end KLOS.Ji.Comp

end
