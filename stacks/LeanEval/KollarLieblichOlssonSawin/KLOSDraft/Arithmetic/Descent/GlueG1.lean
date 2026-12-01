module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2

set_option maxSynthPendingDepth 3

/-!
# G1: `Pic⁰(T_K) → 𝒥(K ⊗ A)` is onto, for a family with a section

See `blueprint/B-LNT-G3-glueG1.md`.  For `K` algebraically closed and a section `σ` of `π`, a
section `y ∈ 𝒥(K ⊗ A)` is the class `cls_PB(y) = y^*PB` of the rigidified Poincaré bundle `PB` on
`T ×_U 𝒥` (restricted to the chart).  `RelJacobianK.PoincareCompat` says that `Φ` is the inverse of
`cls_PB`; surjectivity of `Φ` is then immediate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
  KLOS.MordellWeil.Weak.Spreading Stacks.SheafOfModules

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {h : Setting k U T j π} {K : Type u} [Field K] [Algebra k K]
  {f : k[X]} {c : Chart (j ≫ P1.toSpec k) f} (R : RelJacobian h c)

/-- `T ×_U Spec (K ⊗ A) ⟶ T_K`: the restriction of `T_K` to the chart. -/
def chartToBase (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    relFibre c π (inclA f K) ⟶ baseChangeK (j ≫ P1.toSpec k) π K :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] Localization.Away f).toRingHom))
    (by
      have h1 : pullback.fst π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) ≫ π =
          pullback.snd π (Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι) ≫
            Spec.map (CommRingCat.ofHom (inclA f K)) ≫ c.ι := pullback.condition
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, c.comp]
      have e : CommRingCat.ofHom (algebraMap k (Localization.Away f)) ≫
            CommRingCat.ofHom (inclA f K) = CommRingCat.ofHom (algebraMap k K) ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
              K →ₐ[k] K ⊗[k] Localization.Away f).toRingHom := by
        ext x
        simp [inclA, Algebra.TensorProduct.algebraMap_apply]
      rw [← Spec.map_comp, e, Spec.map_comp]
      rfl)

/-- The classifying map `T ×_U Spec S ⟶ T ×_U 𝒥` of a point `b ∈ 𝒥(S)` (cf. `R2.clsMap`, which is
for fields). -/
def clsMapG (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
    {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S)
    (b : PtsAt 𝒥 (ψ.comp (algebraMap (Localization.Away f) (Localization.Away f)))) :
    relFibre c π ψ ⟶ prodScheme c π 𝒥 (Localization.Away f) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ)) (by
      have hc : pullback.fst π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) ≫ π =
          pullback.snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) ≫
            Spec.map (CommRingCat.ofHom ψ) ≫ c.ι := pullback.condition
      rw [hc]; simp only [Category.assoc]; rw [← Spec.map_comp_assoc]; rfl))
    (pullback.snd _ _ ≫ ((restrictPts 𝒥 ψ).symm b).left) (by
      have hb := Over.w ((restrictPts 𝒥 ψ).symm b)
      simp only [Over.mk_hom] at hb
      rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _)

/-- The rigidification map `Spec A ⟶ T ×_U 𝒥`, `u ↦ (σ(u), 0)`. -/
def rigidMap (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f))))
    [GrpObj 𝒥] : Spec (CommRingCat.of (Localization.Away f)) ⟶
      prodScheme c π 𝒥 (Localization.Away f) :=
  pullback.lift (c.ι ≫ σ) (𝟙 _) (by simp [hσ]) ≫
    clsMapG (c := c) 𝒥 (RingHom.id (Localization.Away f)) 1

/-- **`Φ` is the inverse of the classifying map of the (rigidified) Poincaré bundle `PB`.**
`PB` is a line bundle on `T ×_U 𝒥`; the rigidification `pullbackPicardHom (rigidMap σ hσ 𝒥) PB = 0`
is a separate hypothesis `hPB` of the consumers.  For every section `y ∈ 𝒥(K ⊗ A)`:
(i') every class `x ∈ Pic(T_K)` restricting to `y^*PB` on the chart lies in `D.P0` (a property of `D`;
`P0` = degree-`0` classes), and (ii) every `x ∈ D.P0` restricting to `y^*PB` has `Φ x = y`.
That such an `x` exists is `surjective_pullbackPicardHom_chartToBase` (`GlueG1b.lean`). -/
def RelJacobianK.PoincareCompat (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup)
    (D : RelJacobianK h c R K) : Prop :=
  (∀ (y : Sec f R.J K) (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup),
      pullbackPicardHom (chartToBase c π K) x =
          pullbackPicardHom (clsMapG (c := c) R.J (inclA f K) y) PB → x ∈ D.P0) ∧
    ∀ (x : D.P0) (y : Sec f R.J K),
      pullbackPicardHom (chartToBase c π K) (x : _) =
          pullbackPicardHom (clsMapG (c := c) R.J (inclA f K) y) PB →
        D.Φ (Multiplicative.ofAdd x) = y

end KLOS.Descent

end
