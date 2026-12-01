module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GPoints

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
  Polynomial TensorProduct KLOS.Neron KLOS.Neron.Spec.G.R2
  KLOS.MordellWeil.Weak.Spreading Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K]
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab} {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- `T ×_U Spec (K ⊗ A) ⟶ T_K`: the restriction of `T_K` to the chart. -/
def chartToBase (c : Chart (j ≫ cb) Ab) (π : T ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    relFibre c π (inclA (k := k) Ab K) ⟶ baseChangeK (j ≫ cb) π K :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] Ab).toRingHom))
    (by
      have h1 : pullback.fst π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) ≫ π =
          pullback.snd π (Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι) ≫
            Spec.map (CommRingCat.ofHom (inclA (k := k) Ab K)) ≫ c.ι := pullback.condition
      rw [← Category.assoc, h1, Category.assoc, Category.assoc, c.comp]
      have e : CommRingCat.ofHom (algebraMap k (Ab)) ≫
            CommRingCat.ofHom (inclA (k := k) Ab K) = CommRingCat.ofHom (algebraMap k K) ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
              K →ₐ[k] K ⊗[k] Ab).toRingHom := by
        ext x
        simp [inclA, Algebra.TensorProduct.algebraMap_apply]
      rw [← Spec.map_comp, e, Spec.map_comp]
      rfl)

/-- The classifying map `T ×_U Spec S ⟶ T ×_U 𝒥` of a point `b ∈ 𝒥(S)` (cf. `R2.clsMap`, which is
for fields). -/
def clsMapG (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
    {S : Type u} [CommRing S] (ψ : Ab →+* S)
    (b : PtsAt 𝒥 (ψ.comp (algebraMap (Ab) (Ab)))) :
    relFibre c π ψ ⟶ prodScheme c π 𝒥 (Ab) :=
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
def rigidMap (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (𝒥 : Over (Spec (CommRingCat.of (Ab))))
    [GrpObj 𝒥] : Spec (CommRingCat.of (Ab)) ⟶
      prodScheme c π 𝒥 (Ab) :=
  pullback.lift (c.ι ≫ σ) (𝟙 _) (by simp [hσ]) ≫
    clsMapG (c := c) 𝒥 (RingHom.id (Ab)) 1

/-- **`Φ` is the inverse of the classifying map of the rigidified Poincaré bundle.**  There is a
line bundle `PB` on `T ×_U 𝒥`, trivialised along `σ`, such that for every section `y ∈ 𝒥(K ⊗ A)`
(i) every class `x ∈ Pic(T_K)` restricting to `y^*PB` on the chart lies in `D.P0` (i.e. `P0` is the
group of degree-`0` classes; a property of `D`), and (ii) every `x ∈ D.P0` restricting to `y^*PB`
has `Φ x = y`.  That such an `x` exists at all is `surjective_pullbackPicardHom_chartToBase`
(`GlueG1b.lean`), so `relJacobianK_surjective_of_section` follows. -/
def RelJacobianK.PoincareCompat (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (D : RelJacobianK h c J K) :
    Prop :=
  ∃ PB : (prodScheme c π J (Ab)).picardGroup,
    pullbackPicardHom (rigidMap (c := c) σ hσ J) PB = 0 ∧
    (∀ (y : Sec (k := k) Ab J K) (x : (baseChangeK (j ≫ cb) π K).picardGroup),
      pullbackPicardHom (chartToBase c π K) x =
          pullbackPicardHom (clsMapG (c := c) J (inclA (k := k) Ab K) y) PB → x ∈ D.P0) ∧
    ∀ (x : D.P0) (y : Sec (k := k) Ab J K),
      pullbackPicardHom (chartToBase c π K) (x : _) =
          pullbackPicardHom (clsMapG (c := c) J (inclA (k := k) Ab K) y) PB →
        D.Φ (Multiplicative.ofAdd x) = y

end KLOS.Descent.G

end
