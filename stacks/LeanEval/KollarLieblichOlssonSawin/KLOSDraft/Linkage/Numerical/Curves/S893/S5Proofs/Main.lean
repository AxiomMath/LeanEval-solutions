module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S5Proofs.TensorPowDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.Formula

set_option maxSynthPendingDepth 3

/-!
# S5: proof of `ptsDeg_zeroScheme_eq_mul_cycleDegree`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- For a reduced scheme-theoretic intersection of `D_c` with a closed subscheme `I`,
`dim_k Γ(D_c ∩ I, 𝒪) = Σ_{z ∈ D_c ∩ I} [κ(z):k]`. -/
theorem finrank_globalSections_comap_eq_ptsDeg' (I : C.IdealSheafData) (c : C)
    [IsFinite ((I.comap (Stacks.Chow.integralComponentAt c).subschemeι).subschemeι ≫
        ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC))]
    (hred : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      I.subschemeι)) :
    letI := idealSubschemeAlgebra ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC)
      (I.comap (Stacks.Chow.integralComponentAt c).subschemeι)
    Module.finrank k Γ((I.comap (Stacks.Chow.integralComponentAt c).subschemeι).subscheme, ⊤) =
      ptsDeg fC (closure {c} ∩ (I.support : Set C)) := by
  haveI : IsReduced (I.comap (Stacks.Chow.integralComponentAt c).subschemeι).subscheme :=
    isReduced_of_isOpenImmersion (I.comapIso (Stacks.Chow.integralComponentAt c).subschemeι).hom
  refine (finrank_globalSections_eq_finsum_of_isFinite _).trans ?_
  have hr : Set.range ((I.comap (Stacks.Chow.integralComponentAt c).subschemeι).subschemeι ≫
        (Stacks.Chow.integralComponentAt c).subschemeι) = closure {c} ∩ (I.support : Set C) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, Set.image_preimage_eq_inter_range,
      Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt,
      Set.inter_comm]
  rw [← hr, ← finsum_finrank_residueField_eq_ptsDeg_range, Category.assoc]

theorem ptsDeg_zeroScheme_eq_mul_cycleDegree_main [IsProper fC]
    (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] (m : ℕ)
    (s : Γ(pw L m, ⊤)) (c : C) (hc : coheight c = 0) (hc1 : height c = 1)
    (hnot : ¬ closure {c} ⊆ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C))
    (hred : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      (Stacks.Chow.zeroSchemeOfSection C (pw L m) s).subschemeι)) :
    (ptsDeg fC (closure {c} ∩ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C)) : ℤ)
      = m * cycleDegree k fC L c := by
  have hdimC : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ 1 := by
    have h := topologicalKrullDim_closure_singleton_eq_height c
    have h2 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
      (Stacks.Chow.integralComponentAt c).subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h,
      hc1] at h2
    exact h2.symm.le.trans (by simp)
  haveI : IsIntegral (Stacks.Chow.integralComponentAt c).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt c
  haveI : IsProper ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC) := inferInstance
  haveI hLc : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
  have hd : (height c).toNat = 1 := by rw [hc1]; rfl
  have hcd : cycleDegree k fC L c = invertibleCurveDegree k
      ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC) hdimC
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
    have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ d)
        (hd : d = 1), intersectionNumber k fC (Stacks.Chow.integralComponentAt c).subschemeι d h
          (fun _ => L) = invertibleCurveDegree k
            ((Stacks.Chow.integralComponentAt c).subschemeι ≫ fC) hdimC
            ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
      rintro d h rfl
      exact intersectionNumber_one_eq_invertibleCurveDegree k fC _ hdimC L
    unfold cycleDegree
    rw [dif_pos (hd ▸ hdimC)]
    exact key _ _ hd
  haveI : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 (pw L m) := inferInstance
  haveI : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj (pw L m)) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  set ι := (Stacks.Chow.integralComponentAt c).subschemeι with hι
  set Z := Stacks.Chow.zeroSchemeOfSection C (pw L m) s with hZdef
  set J := Z.comap ι with hJ
  have hZ := Stacks.Divisors.zeroScheme_pullback ι (pw L m) s
  set M := (Scheme.Modules.pullback ι).obj (pw L m)
  set τ := AlgebraicGeometry.pullbackGlobalSections ι (pw L m) s
  have hτ : τ ≠ 0 := by
    intro h0
    have hbot : Stacks.Divisors.zeroScheme _ M τ = ⊥ := by
      rw [h0]
      ext U : 2
      rw [Stacks.Divisors.zeroScheme_ideal]
      change _ = (⊥ : _root_.Ideal _)
      rw [eq_bot_iff, Ideal.span_le]
      rintro _ ⟨φ, rfl⟩
      simp
    have hc' : c ∈ Set.range ι.base := by
      rw [hι, Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
      exact subset_closure rfl
    obtain ⟨y, hy⟩ := hc'
    have hy' : y ∈ ((Stacks.Divisors.zeroScheme _ M τ).support : Set _) := by
      rw [hbot]; trivial
    rw [hZ, Scheme.IdealSheafData.support_comap] at hy'
    have hcZ : c ∈ (Z.support : Set C) := by
      have h3 : c ∈ (Stacks.Divisors.zeroScheme C (pw L m) s).support := by simpa [hy] using hy'
      exact h3
    exact hnot (closure_minimal (by simpa using hcZ) Z.support.isClosed)
  set s' := (Stacks.NonvanishingSpelling.sectionsEquiv _ M).symm τ with hsdef
  have hev : s'.eval (Opposite.op ⊤) = τ :=
    (Stacks.NonvanishingSpelling.sectionsEquiv _ M).apply_symm_apply τ
  have hs : s'.eval (Opposite.op ⊤) ≠ 0 := by rw [hev]; exact hτ
  haveI hcart : Stacks.Divisors.IsEffectiveCartierDivisor J := by
    have := Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero _ M s' hs
    rwa [hev, hZ] at this
  have hdeg := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one k
    (ι ≫ fC) hdimC M s' hs J (by rw [hev]; exact hZ)
  haveI := isFinite_divisorSubscheme k (ι ≫ fC) hdimC J
  have hpt := finrank_globalSections_comap_eq_ptsDeg' (fC := fC) Z c hred
  have e : (Scheme.Modules.pullback ι).obj (pw L m) ≅
      Stacks.Ample.tensorPowModule _ ((Scheme.Modules.pullback ι).obj L) (m : ℤ) :=
    Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L m
  have h1 := invertibleCurveDegree_eq_of_iso k (ι ≫ fC) hdimC e
  have h2 := invertibleCurveDegree_tensorPowModule_natCast (ι ≫ fC) hdimC
    ((Scheme.Modules.pullback ι).obj L) m
  rw [hcd]
  letI := idealSubschemeAlgebra (ι ≫ fC) J
  have h4 : (Module.finrank k Γ(J.subscheme, ⊤) : ℤ) = ptsDeg fC (closure {c} ∩ (Z.support : Set C)) :=
    by exact_mod_cast hpt
  rw [← h4, ← hdeg, h1, h2]

end KLOS.S893

end
