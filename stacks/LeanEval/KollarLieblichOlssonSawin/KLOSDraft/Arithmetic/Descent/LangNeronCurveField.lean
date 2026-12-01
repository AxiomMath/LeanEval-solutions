module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLntAux2Max
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveFieldAux

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron, degenerate case: the base `A` is a field

If the smooth `k`-domain `A` is a field (`k` algebraically closed), then `A ≅ k` (Zariski's lemma)
and `J` is an abelian variety over `k`.  The pair `(J, id)` is a constant pair, so maximality of
`(B, τ)` gives `n > 0` and `h : J ⟶ B` with `idⁿ = h ≫ τ`; hence every `y ∈ J(A)` has
`yⁿ = τ(h y) ∈ τB(k)`, and the trivial datum (`Q = 1`) works.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- If `A` is a field of finite type over the algebraically closed `k`, then `k → A` is bijective. -/
theorem algebraMap_bijective_of_isField [IsAlgClosed k] [Algebra.FiniteType k A] (hA : IsField A) :
    Function.Bijective (algebraMap k A) := by
  letI : Field A := hA.toField
  haveI : Nontrivial A := hA.nontrivial
  obtain ⟨e⟩ := exists_algHom_of_finiteType k A
  have hinj : Function.Injective (algebraMap k A) := (algebraMap k A).injective
  refine ⟨hinj, fun a => ⟨e a, ?_⟩⟩
  apply e.injective
  simp

/-- **Shioda–Tate datum when the base is a field.**  Route: `A` is a field of finite type over the
algebraically closed `k` (smooth ⇒ finite presentation), so `algebraMap k A` is bijective (Zariski's
lemma, `Algebra.IsIntegral` of a finite type field extension + `IsAlgClosed.algebraMap_surjective`
style lemmas); `(J, id)` transported to a constant pair over `A ≅ k` (grep `IsConstantPair`,
`baseChangeFun`, TraceDefs/TraceCore for how constant pairs are built; for `A = k` the base change
along `k → A` is an iso); apply `hτ` (IsMaxConstantPair', TraceMaxGeneric.lean:56) with `f = 1` to get
`n`, `h` with `idⁿ = (h × U) ≫ τ`; evaluate on a section `y` (`traceAt`, `PtsAt.ofSection`).
Take `Q := Unit`-like trivial group (`Multiplicative Unit` / `PUnit`), `ψ := 1`. -/
theorem exists_shiodaTate_datum_of_isField [IsAlgClosed k] [CharZero k] [IsDomain A]
    [Algebra.Smooth k A] (hA : IsField A)
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Group.FG Q) (ψ : Sections J →* Q) (n : ℕ), 0 < n ∧
      ∀ y : Sections J, ψ y = 1 →
        ∃ a : constPts B k, PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ n =
          traceAt B J τ a := by
  haveI : Algebra.FiniteType k A := inferInstance
  have hbij := algebraMap_bijective_of_isField (k := k) hA
  letI : Field A := hA.toField
  haveI : Nontrivial A := hA.nontrivial
  let g := specStruct k A
  haveI hgiso : IsIso g := by
    unfold g specStruct
    haveI : IsIso (CommRingCat.ofHom (algebraMap k A)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hbij
    infer_instance
  have hf : g ≫ inv g = 𝟙 _ := IsIso.hom_inv_id g
  let B' : Over (Spec (CommRingCat.of k)) := (Over.pullback (inv g)).obj J
  haveI : IsAbelianScheme B' := isAbelianScheme_pullback (inv g) J
  haveI : IsAbelianVariety k B' := isAbelianVariety_of_isAbelianScheme_spec B'
  let e : J ≅ (baseChangeFun k A).obj B' := (thetaGen g (inv g) hf).app J
  haveI : IsMonHom e.hom := thetaGen_isMonHom g (inv g) hf J
  let τ' : (baseChangeFun k A).obj B' ⟶ J := e.inv
  haveI : IsMonHom τ' := inferInstanceAs (IsMonHom e.inv)
  have hmax := isMaxConstantPair_of_max' J B τ hτ
  have hconst : IsConstantPair (Over.mk (specStruct k A)) J B' τ' := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    haveI : IsIso τ'.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    refine ⟨⊤, ?_, inferInstance⟩
    haveI : Nonempty (Spec (CommRingCat.of A)) :=
      (PrimeSpectrum.nonempty_iff_nontrivial (R := A)).2 inferInstance
    exact ⟨⟨Classical.arbitrary (Spec (CommRingCat.of A)), trivial⟩⟩
  obtain ⟨n, h, hn, _, hfac⟩ := hmax.factors B' τ' hconst
  -- the section `y` viewed as a `k`-point of `B'`
  have hy : ∀ y : Sections J, y.left ≫ J.hom = 𝟙 _ := fun y => by simpa using Over.w y
  have hspk : specStruct k k = 𝟙 (Spec (CommRingCat.of k)) := by
    simp [specStruct]
  have hid0 : Spec.map (CommRingCat.ofHom (algebraMap A (TensorProduct k A k))) ≫ g =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := A)
        (B := k)).toRingHom) := by
    unfold g specStruct
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  refine ⟨PUnit, inferInstance, inferInstance, 1, n, hn, fun y _ => ?_⟩
  let p : Spec (CommRingCat.of k) ⟶ J.left := inv g ≫ y.left
  have hp : p ≫ J.hom = 𝟙 (Spec (CommRingCat.of k)) ≫ inv g := by
    show inv g ≫ y.left ≫ J.hom = 𝟙 _ ≫ inv g
    rw [hy y]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let pt : (Over.mk (specStruct k k) : Over (Spec (CommRingCat.of k))) ⟶ B' :=
    Over.homMk (pullback.lift p (𝟙 (Spec (CommRingCat.of k))) hp) (by
      show _ ≫ pullback.snd J.hom (inv g) = specStruct k k
      rw [pullback.lift_snd, hspk])
  refine ⟨pt ≫ h, ?_⟩
  let a'' : constPts B' (TensorProduct k A k) :=
    constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := k)) pt
  have hev : evalAt (A' := TensorProduct k A k) τ' a'' =
      PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y := by
    set u := Spec.map (CommRingCat.ofHom (algebraMap A (TensorProduct k A k))) with hu
    have hu' : (CartesianMonoidalCategory.toUnit
        (Over.mk (Spec.map (CommRingCat.ofHom (baseChangeHom (k := k) (A := A) k))) :
          Over (Spec (CommRingCat.of A)))).left = u := by
      exact (Category.comp_id _).symm.trans (Over.w _)
    have hS : (PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y).left = u ≫ y.left := by
      show (CartesianMonoidalCategory.toUnit _ ≫ y).left = _
      rw [Over.comp_left, hu']
    have hew : e.hom.left ≫ pullback.snd B'.hom g = J.hom := Over.w e.hom
    have hthf : e.hom.left ≫ pullback.fst B'.hom g ≫ pullback.fst J.hom (inv g) = 𝟙 J.left :=
      thetaGen_fst g (inv g) hf J
    have hcond : pullback.fst B'.hom g ≫ pullback.snd J.hom (inv g) =
        pullback.snd B'.hom g ≫ g := pullback.condition
    have hinc : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := A)
        (B := k)).toRingHom) ≫ inv g = u := by
      rw [← hid0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have hay : a''.left = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := k) (A := A) (B := k)).toRingHom) ≫ pt.left := rfl
    have hl : liftPt (A := A) a'' = PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ≫ e.hom := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [liftPt_left_fst, Over.comp_left, hS, hay]
          simp only [Category.assoc]
          rw [hthf, Category.comp_id]
          have : pt.left ≫ pullback.fst J.hom (inv g) = p := pullback.lift_fst _ _ _
          rw [this]
          simp only [p, ← Category.assoc, hinc]
        · rw [liftPt_left_fst, Over.comp_left, hS, hay]
          have h2 : pt.left ≫ pullback.snd J.hom (inv g) = 𝟙 _ := pullback.lift_snd _ _ _
          have h3 : pullback.fst B'.hom g ≫ pullback.snd J.hom (inv g) = pullback.fst B'.hom g ≫ B'.hom := rfl
          simp only [Category.assoc]
          erw [h2, Category.comp_id]
          rw [h3, pullback.condition, ← Category.assoc (Over.Hom.left e.hom), hew,
            ← Category.assoc y.left, hy y]
          erw [Category.id_comp]
          exact hid0.symm
      · rw [liftPt_left_snd, Over.comp_left, hS]
        simp only [Category.assoc]
        rw [hew, hy y]
        exact (Category.comp_id _).symm
    unfold evalAt
    rw [hl, Category.assoc]
    show _ ≫ (e.hom ≫ e.inv) = _
    rw [e.hom_inv_id]
    exact Category.comp_id _
  have h1 : traceAt B J τ (pt ≫ h) = evalAt (A' := TensorProduct k A k) (τ' ^ n) a'' := by
    rw [hfac]
    unfold traceAt
    have e : constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := k)) (pt ≫ h) =
        a'' ≫ h := (Category.assoc _ _ _).symm
    rw [e]
    exact (evalAt_map (A := A) (A' := TensorProduct k A k) h τ a'').symm
  rw [h1]
  exact ((evalAtHom (A' := TensorProduct k A k) (J := J) a'').map_pow τ' n).trans
    (by rw [show (evalAtHom (A' := TensorProduct k A k) (J := J) a'') τ' = _ from hev]) |>.symm

end KLOS.Descent

end
