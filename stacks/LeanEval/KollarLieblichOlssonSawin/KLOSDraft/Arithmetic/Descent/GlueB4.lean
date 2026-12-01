module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4: spreading out from `K = K̄` to a finitely generated subfield, and base change back

See `blueprint/B-LNT-G3-glueB4.md`.  Namespace `KLOS.Descent.Glue`.

* `exists_spread` (S1+S2): a smooth `K`-domain `R`, two `K`-points `w w'` and an invertible sheaf
  `𝓛` on `T_K ×_K Spec R` come from a finitely generated subfield `k₁ ⊆ K` over `k`.
* `exists_picMorphism_of_pts`: from a point `s ∈ J(Ā ⊗_K R)` (e.g. the base change of the
  `k₁`-point produced by B2') to a morphism `ψ : V × Ū ⟶ J̄` with the prescribed values at
  `K`-points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
  KLOS.Descent

universe u

namespace KLOS.Descent.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U} {f : k[X]}

section Spread

variable (c : Chart (j ≫ P1.toSpec k) f)

/-- The map `T_K ⟶ T_{k₁}` for `k₁ ⊆ K` (over `k`). -/
def baseChangeStageMap (k₁ K : Type u) [Field k₁] [Field K] [Algebra k k₁] [Algebra k K]
    [Algebra k₁ K] [IsScalarTower k k₁ K] :
    baseChangeK (j ≫ P1.toSpec k) π K ⟶ baseChangeK (j ≫ P1.toSpec k) π k₁ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k₁ K)))
    (by
      rw [Category.assoc]
      have := spec_map_tower k k₁ K
      unfold specExt
      rw [this]
      exact pullback.condition)

@[reassoc (attr := simp)] theorem baseChangeStageMap_snd (k₁ K : Type u) [Field k₁] [Field K]
    [Algebra k k₁] [Algebra k K] [Algebra k₁ K] [IsScalarTower k k₁ K] :
    baseChangeStageMap (j := j) (π := π) k₁ K ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k₁ K)) := pullback.lift_snd _ _ _

/-- The map `T_K ×_K Spec R ⟶ T_{k₁} ×_{k₁} Spec Rr` attached to `φ : Rr → R` over `k₁ → K`. -/
def famSpread (k₁ K : Type u) [Field k₁] [Field K] [Algebra k k₁] [Algebra k K]
    [Algebra k₁ K] [IsScalarTower k k₁ K] (Rr R : Type u) [CommRing Rr] [CommRing R]
    [Algebra k₁ Rr] [Algebra K R] (φ : Rr →+* R)
    (hφ : φ.comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) :
    famScheme (j := j) K R π ⟶ famScheme (j := j) k₁ Rr π :=
  pullback.lift (pullback.fst _ _ ≫ baseChangeStageMap k₁ K)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ)) (by
      rw [Category.assoc, baseChangeStageMap_snd, ← Category.assoc, pullback.condition,
        Category.assoc, ← Spec.map_comp]
      have key : CommRingCat.ofHom (algebraMap k₁ K) ≫ CommRingCat.ofHom (algebraMap K R) =
          CommRingCat.ofHom (algebraMap k₁ Rr) ≫ CommRingCat.ofHom φ :=
        CommRingCat.hom_ext (RingHom.ext fun x => (RingHom.congr_fun hφ x).symm)
      rw [key, Spec.map_comp, Category.assoc])

-- (the former `exists_spread` is superseded by `exists_spread_pts` in `GlueB4Assembly.lean`.)

end Spread

section Eval

variable (c : Chart (j ≫ P1.toSpec k) f) {h : Setting k U T j π}

/-- **Tail of B2 for an arbitrary point.**  A point `s ∈ J(Ā ⊗_K Rr)` (for instance the base change
of the `k₁`-point of B2') defines a morphism `ψ : V × Ū ⟶ J̄` whose values at `K`-points `ρ` are the
specialisations of `s`; so it has the prescribed values `target ρ` as soon as these specialisations
are `target ρ` (for B4: `target ρ = Rep.aj (incA K) (𝓛_ρ)` = `Φ_K(𝓛_ρ)`). -/
theorem exists_picMorphism_of_pts (R : RelJacobian h c)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.FiniteType K Rr]
    [IsDomain (K ⊗[k] Localization.Away f)]
    (s : PtsAt R.J (psiS (f := f) K Rr))
    (target : (Rr →ₐ[K] K) → PtsAt R.J (incA (f := f) K))
    (hs : ∀ ρ : Rr →ₐ[K] K,
      PtsAt.map R.J (rhoS (f := f) K Rr ρ).toRingHom (rhoS_comp_psiS K Rr ρ) s = target ρ) :
    ∃ ψ : (baseChangeFun K (K ⊗[k] Localization.Away f)).obj (Over.mk (specStruct K Rr)) ⟶
        Jbar K R.J,
      ∀ ρ : Rr →ₐ[K] K,
        evalAt (A' := K ⊗[k] Localization.Away f) ψ
          (constPtsMap (Algebra.ofId K (K ⊗[k] Localization.Away f))
            (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        (ptsBar K R.J (algebraMap _ (K ⊗[k] Localization.Away f))).symm (target ρ) := by
  classical
  let s' : PtsAt (Jbar K R.J) (algebraMap (K ⊗[k] Localization.Away f)
      (testRing (f := f) K Rr)) :=
    (ptsBar K R.J (algebraMap _ (testRing (f := f) K Rr))).symm s
  obtain ⟨ψ, hψ⟩ := exists_evalAt_eq (k := K) (A := K ⊗[k] Localization.Away f) Rr s'
  refine ⟨ψ, fun ρ => ?_⟩
  have hρ : (rhoS (f := f) K Rr ρ).toRingHom.comp
      (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)) =
        algebraMap (K ⊗[k] Localization.Away f) (K ⊗[k] Localization.Away f) :=
    RingHom.ext fun a => rhoS_algebraMap K Rr ρ a
  have e1 := evalAt_natural (rhoS (f := f) K Rr ρ) hρ ψ
    (constPtsMap (Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Localization.Away f)
      (B := Rr)) (𝟙 (Over.mk (specStruct K Rr))))
  rw [hψ, constPtsMap_comp] at e1
  have e2 : (rhoS (f := f) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
      (A := K ⊗[k] Localization.Away f) (B := Rr)) = (Algebra.ofId K _).comp ρ := by
    ext r; simp [rhoS]
  have e3 : constPtsMap (Algebra.ofId K (K ⊗[k] Localization.Away f))
      (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) =
      constPtsMap ((rhoS (f := f) K Rr ρ).comp (Algebra.TensorProduct.includeRight (R := K)
        (A := K ⊗[k] Localization.Away f) (B := Rr))) (𝟙 (Over.mk (specStruct K Rr))) := by
    rw [e2, constPtsMap_comp]
  rw [e3, ← e1]
  rw [MulEquiv.eq_symm_apply]
  have e4 := ptsBar_map K R.J _ _ (rhoS (f := f) K Rr ρ).toRingHom hρ s'
  refine e4.trans ?_
  have e5 : ptsBar K R.J (algebraMap (K ⊗[k] Localization.Away f) (testRing (f := f) K Rr)) s' =
      s := MulEquiv.apply_symm_apply _ _
  rw [e5]
  exact hs ρ

end Eval

end KLOS.Descent.Glue

end
