module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueFinal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLntAux

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma G-c: the Shioda–Tate datum of a relative Jacobian with a maximal pair
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]

/-- Replace a finitely generated commutative group of `Type (u+1)` by an isomorphic one in
`Type u`. -/
theorem exists_typeU_of_fg (Q : Type (u + 1)) [CommGroup Q] [hQ : Group.FG Q] :
    ∃ (Q' : Type u) (_ : CommGroup Q') (_ : Group.FG Q') (e : Q ≃* Q'), True := by
  obtain ⟨α, -, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hQ
  let f' : FreeGroup (ULift.{u} α) →* Q := f.comp (FreeGroup.map ULift.down)
  have hf' : Function.Surjective f' :=
    hf.comp (FreeGroup.map_surjective (fun a => ⟨ULift.up a, rfl⟩))
  let e : FreeGroup (ULift.{u} α) ⧸ f'.ker ≃* Q := QuotientGroup.quotientKerEquivOfSurjective f' hf'
  letI : CommGroup (FreeGroup (ULift.{u} α) ⧸ f'.ker) :=
    { (inferInstance : Group (FreeGroup (ULift.{u} α) ⧸ f'.ker)) with
      mul_comm := fun a b => e.injective (by simp [mul_comm]) }
  haveI : Group.FG (FreeGroup (ULift.{u} α) ⧸ f'.ker) :=
    Group.fg_of_surjective (G := Q) (f := e.symm.toMonoidHom) e.symm.surjective
  exact ⟨_, inferInstance, inferInstance, e.symm, trivial⟩

section BarBaseData

variable {Ab : Type u} [CommRing Ab] [Algebra k Ab]

/-- The multiplication map `k ⊗ Ab →ₐ[k] Ab`, inverse of `includeRight`. -/
abbrev barRho (k : Type u) [Field k] (Ab : Type u) [CommRing Ab] [Algebra k Ab] :
    k ⊗[k] Ab →ₐ[k] Ab := (Algebra.TensorProduct.lid k Ab).toAlgHom

theorem barRho_comp_incl :
    (barRho k Ab).comp (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab) =
      AlgHom.id k Ab := by
  ext x
  simp

theorem specMap_barRho_comp :
    specMap (barRho k Ab) ≫ specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab) =
      𝟙 _ := by
  unfold specMap
  rw [← Spec.map_comp]
  have : (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom ≫
      CommRingCat.ofHom (barRho k Ab).toRingHom) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simp
  rw [this]; exact Spec.map_id _

variable (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J]

/-- the comparison `J ⟶ J̄ = Jbar k J` (section of the projection). -/
def barLift : J.left ⟶ (G.Jbar (k := k) k J).left :=
  pullback.lift (𝟙 _) (J.hom ≫ specMap (barRho k Ab)) (by
    rw [Category.assoc]; erw [specMap_barRho_comp]; simp)

@[reassoc (attr := simp)]
theorem barLift_fst : barLift (k := k) J ≫ pullback.fst J.hom
    (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)) = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem barLift_snd : barLift (k := k) J ≫ pullback.snd J.hom
    (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)) =
      J.hom ≫ specMap (barRho k Ab) :=
  pullback.lift_snd _ _ _

theorem barLift_isPullback : IsPullback (barLift (k := k) J) J.hom (G.Jbar (k := k) k J).hom
    (specMap (barRho k Ab)) := by
  have h := IsPullback.of_right (h₁₁ := barLift (k := k) J)
    (h₁₂ := pullback.fst J.hom (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)))
    (h₂₁ := specMap (barRho k Ab))
    (h₂₂ := specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab))
    (v₁₁ := J.hom) (v₁₂ := (G.Jbar (k := k) k J).hom) (v₁₃ := J.hom)
    (by
      have hbig : IsPullback (𝟙 J.left) J.hom J.hom (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
      rw [barLift_fst, specMap_barRho_comp]
      exact hbig)
    (barLift_snd J) (IsPullback.of_hasPullback J.hom _)
  exact h

theorem barLift_mul :
    (μ[J]).left ≫ barLift (k := k) J =
      pullback.map J.hom J.hom (G.Jbar (k := k) k J).hom (G.Jbar (k := k) k J).hom
        (barLift (k := k) J) (barLift (k := k) J) (specMap (barRho k Ab))
        (barLift_isPullback J).w.symm (barLift_isPullback J).w.symm ≫
        (μ[G.Jbar (k := k) k J]).left := by
  refine mul_compat_of_fst' _ J J (specMap (barRho k Ab)) (𝟙 _) specMap_barRho_comp
    (barLift (k := k) J) (barLift_snd J) (𝟙 _) (barLift_fst J) (by simp) ?_
  simp

/-- `J ≅ ρ^* J̄`. -/
def barBaseData : BaseData (barRho k Ab) (G.Jbar (k := k) k J) J :=
  BaseData.ofLift (barRho k Ab) _ J (barLift (k := k) J) (barLift_isPullback J) (barLift_mul J)

theorem barBaseData_proj : (barBaseData (k := k) J).proj = barLift (k := k) J :=
  BaseData.ofLift_proj ..

end BarBaseData

section BarTrace

variable {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsDomain Ab] [IsDomain (k ⊗[k] Ab)]
  (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J]

/-- `ε : (k ⊗ Ab) ⊗ k →ₐ[k] Ab ⊗ k`, `ρ ⊗ id`. -/
abbrev barEps (k : Type u) [Field k] (Ab : Type u) [CommRing Ab] [Algebra k Ab] :
    (k ⊗[k] Ab) ⊗[k] k →ₐ[k] Ab ⊗[k] k :=
  Algebra.TensorProduct.map (barRho k Ab) (AlgHom.id k k)

theorem barEps_comp : (barEps k Ab).toRingHom.comp
    ((baseChangeHom (k := k) (A := k ⊗[k] Ab) k).comp
      (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom) =
      baseChangeHom (k := k) (A := Ab) k := by
  ext x
  simp [baseChangeHom, Algebra.TensorProduct.algebraMap_apply]

/-- Transport of points `J̄((k⊗Ab)⊗k) → J(Ab⊗k)`. -/
def barDown : PtsAt (G.Jbar (k := k) k J) (baseChangeHom (k := k) (A := k ⊗[k] Ab) k) →*
    PtsAt J (baseChangeHom (k := k) (A := Ab) k) :=
  (PtsAt.map J (barEps k Ab).toRingHom (barEps_comp (k := k) (Ab := Ab))).comp
    (ptsPullback (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom J
      (baseChangeHom (k := k) (A := k ⊗[k] Ab) k)).toMonoidHom

theorem barDown_left (y : PtsAt (G.Jbar (k := k) k J) (baseChangeHom (k := k) (A := k ⊗[k] Ab) k)) :
    (barDown J y).left = Spec.map (CommRingCat.ofHom (barEps k Ab).toRingHom) ≫ y.left ≫
      pullback.fst J.hom (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)) := by
  rfl

theorem barDown_ofSection (y : Sections J) :
    barDown J (PtsAt.ofSection _ (baseChangeHom (k := k) (A := k ⊗[k] Ab) k)
      ((sectionsPullback (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom J).symm
        (PtsAt.ofSection J (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom y))) =
      PtsAt.ofSection J (baseChangeHom (k := k) (A := Ab) k) y := by
  simp only [barDown, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [ptsPullback_ofSection, MulEquiv.apply_symm_apply, PtsAt.map_ofSection,
    PtsAt.map_ofSection]

theorem liftPt_barEps {X : Over (Spec (CommRingCat.of k))} (a : constPts X k) :
    (liftPt (A := Ab) (A' := Ab ⊗[k] k)
        (constPtsMap (Algebra.TensorProduct.includeRight : k →ₐ[k] Ab ⊗[k] k) a)).left ≫
        qMapρ (barRho k Ab) X =
      Spec.map (CommRingCat.ofHom (barEps k Ab).toRingHom) ≫
        (liftPt (A := k ⊗[k] Ab) (A' := (k ⊗[k] Ab) ⊗[k] k)
          (constPtsMap (Algebra.TensorProduct.includeRight : k →ₐ[k] (k ⊗[k] Ab) ⊗[k] k) a)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, qMapρ, pullback.map_fst, Category.comp_id,
      liftPt_left_fst, liftPt_left_fst]
    simp only [constPtsMap, Over.comp_left, Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    simp
  · rw [Category.assoc, Category.assoc, qMapρ, pullback.map_snd, ← Category.assoc,
      liftPt_left_snd, liftPt_left_snd, ← Spec.map_comp, ← Spec.map_comp]
    congr 1

theorem barDown_trace (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k (k ⊗[k] Ab)).obj B ⟶ G.Jbar (k := k) k J)
    (τ' : (baseChangeFun k Ab).obj B ⟶ J)
    (hτ' : τ'.left = qMapρ (barRho k Ab) B ≫ τ.left ≫
      pullback.fst J.hom (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)))
    (a : constPts B k) :
    barDown J (traceAt B _ τ a) = traceAt B J τ' a := by
  apply Over.OverMorphism.ext
  rw [barDown_left]
  show _ = (liftPt (A := Ab) (A' := Ab ⊗[k] k)
        (constPtsMap (Algebra.TensorProduct.includeRight : k →ₐ[k] Ab ⊗[k] k) a)).left ≫ τ'.left
  rw [hτ', ← Category.assoc, ← Category.assoc, liftPt_barEps]
  rfl

end BarTrace

/-- **Transport from `k ⊗ A` to `A`** (the chart ring is isomorphic to `k ⊗ A`). -/
theorem exists_datum_of_bar {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsDomain Ab]
    [IsDomain (k ⊗[k] Ab)]
    (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k (k ⊗[k] Ab)).obj B ⟶ G.Jbar (k := k) k J)
    (hτ : IsMaxBar (k := k) J B τ)
    (Q : Type u) [CommGroup Q] [Group.FG Q] (ψ : Sections (G.Jbar (k := k) k J) →* Q) (n : ℕ)
    (hn : 0 < n)
    (hker : ∀ y : Sections (G.Jbar (k := k) k J), ψ y = 1 →
      ∃ a : constPts B k,
        PtsAt.ofSection _ (baseChangeHom (k := k) (A := k ⊗[k] Ab) k) y ^ n =
          traceAt B _ τ a) :
    ∃ (τ' : (baseChangeFun k Ab).obj B ⟶ J),
      IsMaxConstantPair' J B τ' ∧ HasSTDatum J B τ' := by
  haveI : IsAbelianScheme (G.Jbar (k := k) k J) := isAbelianScheme_pullback _ J
  let D := barBaseData (k := k) J
  let p : CPair (Over.mk (specStruct k (k ⊗[k] Ab))) (G.Jbar (k := k) k J) :=
    ⟨B, τ, hτ.isConstantPair⟩
  have hρ : Function.Injective (barRho k Ab) := (Algebra.TensorProduct.lid k Ab).injective
  have hmax := isMaxConstantPair'_resPair (barRho k Ab) hρ 1 (by simp)
    (fun y => ⟨1 ⊗ₜ y, 0, by simp⟩) D p hτ
  have hleft : (resPair (barRho k Ab) hρ D p).τ.left =
      qMapρ (barRho k Ab) B ≫ τ.left ≫
        pullback.fst J.hom (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab)) := by
    have h1 := resPair_τ_fst (barRho k Ab) hρ D p
    have h2 : D.e.hom.left ≫ pullback.fst (G.Jbar (k := k) k J).hom (specMap (barRho k Ab)) =
        barLift (k := k) J := barBaseData_proj J
    rw [h2] at h1
    have h3 := congrArg (· ≫ pullback.fst J.hom
      (specMap (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab))) h1
    simp only [Category.assoc, barLift_fst, Category.comp_id] at h3
    exact h3
  refine ⟨(resPair (barRho k Ab) hρ D p).τ, hmax, Q, inferInstance, inferInstance,
    ψ.comp ((sectionsPullback (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom
      J).symm.toMonoidHom.comp (PtsAt.ofSection J
        (Algebra.TensorProduct.includeRight : Ab →ₐ[k] k ⊗[k] Ab).toRingHom)), n, hn, ?_⟩
  intro y hy
  obtain ⟨a, ha⟩ := hker _ hy
  refine ⟨a, ?_⟩
  have := congrArg (barDown J) ha
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
  rw [map_pow, barDown_ofSection, barDown_trace J B τ _ hleft a] at this
  exact this

/-- **G-c (Shioda–Tate datum of the relative Jacobian over its chart ring).**  Let `X` be a
`RelJacCover` and `(B, τ)` a maximal constant pair of `J̄ = Jbar k X.R.J` over `k ⊗ A_g`
(`IsMaxBar`), and assume `PoincareCompat` (sub-lemma G-b).  Then `X.R.J` (over `A_g`) has a maximal
constant pair `(B', τ')` carrying a Shioda–Tate datum (`HasSTDatum`).

Proof (≈ 3 h):
* `G.Glue.exists_shiodaTate_data` (GGlueFinal.lean:59) at `K = k` with `D := relJacobianK_of_relJacobian`
  (GRelJacobianK.lean:210), `hD := G.Glue.realizes_k` (GRealizes.lean:104), `hP` (smoothness of
  `k ⊗ A_g` from `WE2.smooth_baseChange_chart`, geometric integrality from
  `GSetting.geometricallyIntegral_of_isAlgClosed`; copy the instance set-up of
  `glue_hfg_algClosed`, GRealizes.lean:119) gives `(Q, ψ, n)` for `(B, τ)` and `Jbar k R.J`, with
  `Q : Type (u+1)` (**universe shrink**: a finitely generated group of `Type (u+1)` is isomorphic to
  a quotient of `FreeGroup α`; replace `Q` by its image in a `Type u` copy; or use `ψ.range`
  transported along `Group.fg_iff_exists_freeGroup_hom_surjective`).
* **Transport from `k ⊗[k] A_g` to `A_g`**: `includeRight : A_g ≃ₐ[k] k ⊗[k] A_g` is bijective
  (`Algebra.TensorProduct.lid`).  `Sections (Jbar k J) ≃* Sections J`
  (`sectionsPullback`, BaseChangeSections.lean:71, and the `secEquiv` of GGlue.lean:96); the
  pair `(B, τ)` becomes `(B, τ')` with `τ'` the adjoint of `τ`, and `IsMaxConstantPair'` is
  transported with `isMaxConstantPair'_resPair` (NodesLntAux.lean:612) for the isomorphism
  `ρ = (lid)⁻¹` (`g₁ = 1`, `BaseData` from `BaseData.ofLift`), together with
  `HasSTDatum` (points `PtsAt J (baseChangeHom k)` for `A` vs. `k ⊗ A`). -/
theorem RelJacCover.exists_datum [IsAlgClosed k] [CharZero k] [IsDomain A] (X : RelJacCover k J)
    [Nonempty (Localization.Away X.g →ₐ[k] k)]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k (k ⊗[k] Localization.Away X.g)).obj B ⟶ G.Jbar (k := k) k X.R.J)
    (hτ : IsMaxBar (k := k) X.R.J B τ)
    (hP : (KLOS.Descent.G.relJacobianK_of_relJacobian X.h X.c X.R X.M X.hlink).PoincareCompat
      X.σ X.hσ) :
    ∃ (B' : Over (Spec (CommRingCat.of k))) (_ : GrpObj B')
      (τ' : (baseChangeFun k (Localization.Away X.g)).obj B' ⟶ X.R.J),
      IsMaxConstantPair' X.R.J B' τ' ∧ HasSTDatum X.R.J B' τ' := by
  haveI := X.gbase
  haveI : Algebra.Smooth k (k ⊗[k] Localization.Away X.g) := G.WE2.smooth_baseChange_chart X.h X.c k
  haveI := X.h.geometricallyIntegral_of_isAlgClosed
  obtain ⟨Q, _, _, ψ, n, hn, hker⟩ := G.Glue.exists_shiodaTate_data (K := k) (J := X.R.J) B τ hτ
    X.σ X.hσ (G.relJacobianK_of_relJacobian X.h X.c X.R X.M X.hlink)
    (G.Glue.realizes_k X.h X.c X.R X.M X.hlink) hP
  obtain ⟨Q', _, _, e, -⟩ := exists_typeU_of_fg Q
  obtain ⟨τ', h1, h2⟩ := exists_datum_of_bar X.R.J B τ hτ Q' (e.toMonoidHom.comp ψ) n hn
    (fun y hy => hker y (e.injective (by simpa using hy)))
  exact ⟨B, inferInstance, τ', h1, h2⟩

end KLOS.Descent

end
