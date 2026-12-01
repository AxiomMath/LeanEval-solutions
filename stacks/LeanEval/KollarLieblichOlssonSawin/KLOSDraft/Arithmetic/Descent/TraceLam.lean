module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ConstantFactor
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

set_option maxSynthPendingDepth 3

/-!
# `lam_factor`: a homomorphism `Alb × U_f ⟶ 𝒥_f` from a constant abelian variety factors through
the maximal Chow trace up to a power (`exists_constant_factor` + maximality).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.AV

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

theorem qMap_fst (f : A) (X : Over (Spec (CommRingCat.of k))) :
    qMap f X ≫ pullback.fst X.hom (specStruct k A) = pullback.fst X.hom (specStruct k _) := by
  simp [qMap]

theorem qMap_snd (f : A) (X : Over (Spec (CommRingCat.of k))) :
    qMap f X ≫ pullback.snd X.hom (specStruct k A) =
      pullback.snd X.hom (specStruct k (Localization.Away f)) ≫ locMap f := by
  simp [qMap]

/-- compatibility of the lifted point with base restriction `A → A_f`. -/
theorem liftPt_qMap (f : A) {X : Over (Spec (CommRingCat.of k))} (y : constPts X k) :
    (liftPt (A := Localization.Away f) (constPtsMap (Algebra.ofId k (Localization.Away f)) y)).left ≫
        qMap f X =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫
        (liftPt (A := A) (constPtsMap (Algebra.ofId k A) y)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, qMap_fst, liftPt_left_fst, Category.assoc, liftPt_left_fst]
    simp only [constPtsMap, Over.comp_left, Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
  · rw [Category.assoc, qMap_snd, ← Category.assoc, liftPt_left_snd, Category.assoc,
      liftPt_left_snd, ← Spec.map_comp]
    simp [locMap]

/-- **Factoring via the trace.** -/
theorem lam_factor [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ)
    (f : A) (hf : f ≠ 0) (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    [AlgebraicGeometry.IsAbelianVariety k Alb]
    (lam : (baseChangeFun k (Localization.Away f)).obj Alb ⟶ Jloc f J) [IsMonHom lam] :
    ∃ (N : ℕ) (_ : 0 < N) (h : Alb ⟶ B) (_ : IsMonHom h), ∀ x : constPts Alb k,
      locPt f J (evalAt (A' := Localization.Away f) lam
          (constPtsMap (Algebra.ofId k (Localization.Away f)) x)) ^ N =
        restrictPt f J (evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) (x ≫ h))) := by
  haveI : IsDomain (Localization.Away f) := isDomain_away hf
  haveI : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  haveI : Algebra.FiniteType k (Localization.Away f) := inferInstance
  haveI : IsAbelianScheme (Jloc f J) := isAbelianScheme_Jloc f J
  let U : Over (Spec (CommRingCat.of k)) := Over.mk (specStruct k (Localization.Away f))
  obtain ⟨ρ⟩ := exists_algHom_of_finiteType k (Localization.Away f)
  have hu : (ptOfAlgHom ρ).left ≫ U.hom = 𝟙 _ := by
    have := Over.w (ptOfAlgHom ρ)
    simpa [U, specStruct, ← Spec.map_id] using this
  haveI : IsSeparated U.hom := inferInstance
  haveI : IsReduced U.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (Localization.Away f))))
  haveI : IrreducibleSpace U.left := inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of (Localization.Away f))))
  haveI : GeometricallyIntegral U.hom := by
    haveI := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k U.left U.hom
    haveI := geometricallyReduced_of_isReduced U.hom
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  haveI : LocallyOfFiniteType U.hom := inferInstance
  haveI : IsProper (Jloc f J).hom := inferInstance
  let J' : Over U.left := Jloc f J
  letI : GrpObj J' := Jloc.grp f J
  letI : IsCommMonObj J' := (inferInstance : IsAbelianScheme (Jloc f J)).toIsCommMonObj
  haveI : IsProper J'.hom := inferInstanceAs (IsProper (Jloc f J).hom)
  have hmon : IsMonHom lam := inferInstance
  obtain ⟨C, gC, hC, i, p, hi, hp, d, hd, hcl, W, hW, hfin⟩ :=
    @exists_constant_factor k _ _ _ U (ptOfAlgHom ρ).left hu _ _ _ Alb _ _ J' _ _ _ lam hmon
  haveI hiM : IsMonHom ((baseChangeFun k (Localization.Away f)).map i) :=
    KLOS.AV.isMonHom_pullback_map _ _
  haveI hτ'M : IsMonHom ((baseChangeFun k (Localization.Away f)).map i ≫ lam) := inferInstance
  haveI := hC
  have hc : IsConstantPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J) C
      ((baseChangeFun k (Localization.Away f)).map i ≫ lam) :=
    ⟨hC, hτ'M, W, hW, hfin⟩
  obtain ⟨n, h, hn, hh, heq⟩ := hτ.factors f hf C _ hc
  refine ⟨d * n, Nat.mul_pos hd hn, p ≫ h, inferInstance, fun x => ?_⟩
  let X : constPts Alb (Localization.Away f) := constPtsMap (Algebra.ofId k (Localization.Away f)) x
  let τ' : (baseChangeFun k (Localization.Away f)).obj C ⟶ Jloc f J :=
    (baseChangeFun k (Localization.Away f)).map i ≫ lam
  have e1 : evalAt (A' := Localization.Away f) lam X ^ d =
      evalAt (A' := Localization.Away f) τ'
        (constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p)) := by
    have hpw : evalAt (A' := Localization.Away f) (lam ^ d) X =
        evalAt (A' := Localization.Away f) lam X ^ d :=
      (evalAtHom (A := Localization.Away f) (A' := Localization.Away f) (J := Jloc f J) X).map_pow lam d
    rw [← hpw]
    have : lam ^ d = (baseChangeFun k (Localization.Away f)).map p ≫ τ' := hcl.symm
    rw [this, evalAt_map]
    rfl
  have e2 : locPt f J (evalAt (A' := Localization.Away f) lam X) ^ (d * n) =
      locPt f J (evalAt (A' := Localization.Away f) (τ' ^ n)
        (constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p))) := by
    haveI : IsMonHom τ' := hτ'M
    have hpw : evalAt (A' := Localization.Away f) (τ' ^ n)
        (constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p)) =
        evalAt (A' := Localization.Away f) τ'
        (constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p)) ^ n :=
      (evalAtHom (A := Localization.Away f) (A' := Localization.Away f) (J := Jloc f J) _).map_pow τ' n
    rw [pow_mul, ← locPt_pow, e1, hpw, locPt_pow]
  rw [e2]
  apply Over.OverMorphism.ext
  let Y : constPts C (Localization.Away f) :=
    constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p)
  have key : (locPt f J (evalAt (A' := Localization.Away f) (τ' ^ n) Y)).left =
      (liftPt (A := Localization.Away f) (Y ≫ h)).left ≫ qMap f B ≫ τ.left := by
    show (liftPt (A := Localization.Away f) Y ≫ τ' ^ n).left ≫ fstLoc f J = _
    rw [Over.comp_left, Category.assoc]
    have := heq
    change (τ' ^ n).left ≫ fstLoc f J = _ at this
    rw [this, ← Category.assoc, ← Over.comp_left, ← liftPt_comp]
  -- the right-hand side
  have key2 : (restrictPt f J (evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) (x ≫ p ≫ h)))).left =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫
        (liftPt (A := A) (constPtsMap (Algebra.ofId k A) (x ≫ p ≫ h))).left ≫ τ.left := by
    rfl
  rw [key, key2]
  have hY : Y ≫ h = constPtsMap (Algebra.ofId k (Localization.Away f)) (x ≫ p ≫ h) := by
    simp only [Y]
    rw [constPtsMap_comp_right, Category.assoc]
  rw [hY, ← Category.assoc, liftPt_qMap f (x ≫ p ≫ h)]
  simp only [Category.assoc]

end KLOS.Descent
end
