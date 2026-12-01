module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadMorphismEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMono
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMul

set_option maxSynthPendingDepth 3

/-!
# (S3 core) Spreading a scheme-level homomorphism `B₀_L ×_L Spec(L⊗S) ⟶ J_{L⊗S}` to a finite subextension

`B₀` is a group scheme over a finite subextension `k₁₀ ⊆ L`, `J → Spec S` a group scheme locally of
finite presentation.  A homomorphism `σ : (B₀)_{L⊗S} ⟶ J_{L⊗S}` of group schemes over `Spec (L ⊗ S)`
comes from a homomorphism `σ₂` over `Spec (k₂ ⊗ S)` for some finite `k₂ ⊇ k₁₀` (EGA IV 8.8).
Pointwise formulation (via `evalSch`, `pullLift`).  Ingredients: `spread_morphism`,
`spread_morphism_eq`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S] (J : Over (Spec (CommRingCat.of S))) [GrpObj J]

/-- **(S3 core)**, with a prescribed finite subextension `m ⊆ k₂`.  -/
theorem spread_hom_core_ge [Algebra.IsAlgebraic k₀ L] [LocallyOfFinitePresentation J.hom]
    [Algebra.FiniteType k₀ S]
    (k₁₀ : IntermediateField k₀ L) [FiniteDimensional k₀ k₁₀]
    (m : IntermediateField k₀ L) [FiniteDimensional k₀ m]
    (B₀ : Over (Spec (CommRingCat.of k₁₀))) [GrpObj B₀] [QuasiCompact B₀.hom]
    [QuasiSeparated B₀.hom]
    (σ : Bbc k₀ L S (BbcG (algebraMap k₁₀ L) B₀) ⟶ Jbc k₀ L S J) [IsMonHom σ] :
    ∃ (k₂ : IntermediateField k₀ L) (hle : k₁₀ ≤ k₂) (_ : m ≤ k₂) (_ : FiniteDimensional k₀ k₂)
      (σ₂ : Bbc k₀ k₂ S (BbcG (IntermediateField.inclusion hle).toRingHom B₀) ⟶
        Jbc k₀ k₂ S J) (_ : IsMonHom σ₂),
      ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₀ (θ.comp (algebraMap k₁₀ L))),
        evalSch k₀ L S J _ σ θ ψ h (pullLift (algebraMap k₁₀ L) B₀ θ rfl x) =
          evalSch k₀ k₂ S J _ σ₂ (θ.comp (algebraMap k₂ L)) ψ
            (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h)
            (pullLift (IntermediateField.inclusion hle).toRingHom B₀ (θ.comp (algebraMap k₂ L))
              (by rw [RingHom.comp_assoc]; rfl) x) := by
  have hrL : rL k₀ L S k₁₀ = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L)
      (B := S)).comp (algebraMap k₁₀ L) := rfl
  let a : pullback B₀.hom (Spec.map (CommRingCat.ofHom (rL k₀ L S k₁₀))) ⟶ J.left :=
    (Niso k₀ S B₀ (algebraMap k₁₀ L) (rL k₀ L S k₁₀) hrL).inv ≫ σ.left ≫ pullback.fst _ _
  have ha : a ≫ J.hom = pullback.snd B₀.hom _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S →ₐ[k₀] L ⊗[k₀] S).toRingHom) := by
    have h1 : σ.left ≫ (Jbc k₀ L S J).hom = (Bbc k₀ L S (BbcG (algebraMap k₁₀ L) B₀)).hom :=
      Over.w σ
    have h2 := Niso_hom_snd (B₀ := B₀) (k₀ := k₀) (S := S) (algebraMap k₁₀ L) (rL k₀ L S k₁₀) hrL
    show (Niso k₀ S B₀ (algebraMap k₁₀ L) (rL k₀ L S k₁₀) hrL).inv ≫ σ.left ≫
      pullback.fst _ _ ≫ J.hom = _
    rw [pullback.condition, ← Category.assoc σ.left, show σ.left ≫ pullback.snd J.hom _ = _ from h1,
      ← h2]
    simp
  haveI : FiniteDimensional k₀ ↥(k₁₀ ⊔ m) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨K, hle, hmK, g, hg1, hg2⟩ := spread_lfp (M := k₁₀ ⊔ m) (le_sup_left) B₀.hom J.hom a ha
  have hrK : rk k₀ L S k₁₀ K.1 hle = (Algebra.TensorProduct.includeLeftRingHom (R := k₀)
      (A := K.1) (B := S)).comp (IntermediateField.inclusion hle).toRingHom := rfl
  let σ₂ := sigmaOf J (IntermediateField.inclusion hle).toRingHom (rk k₀ L S k₁₀ K.1 hle) hrK g hg2
  have hcore : ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₀ (θ.comp (algebraMap k₁₀ L))),
        evalSch k₀ L S J _ σ θ ψ h (pullLift (algebraMap k₁₀ L) B₀ θ rfl x) =
          evalSch k₀ K.1 S J _ σ₂ (θ.comp (algebraMap K.1 L)) ψ
            (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h)
            (pullLift (IntermediateField.inclusion hle).toRingHom B₀ (θ.comp (algebraMap K.1 L))
              (by rw [RingHom.comp_assoc]; rfl) x) := by
    intro R _ θ ψ h x
    apply Over.OverMorphism.ext
    have e1 := evalSch_left J (algebraMap k₁₀ L) (rL k₀ L S k₁₀) hrL σ θ ψ h x
    have e2 := evalSch_sigmaOf_left J (IntermediateField.inclusion hle).toRingHom
      (rk k₀ L S k₁₀ K.1 hle) hrK g hg2 (θ.comp (algebraMap K.1 L)) ψ
      (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h) x
    refine e1.trans (Eq.trans ?_ e2.symm)
    show _ ≫ a = _
    rw [← hg1, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, spreadLeg_fst, pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, spreadLeg_snd, pullback.lift_snd_assoc, ← Spec.map_comp]
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      have hring : (tensLift k₀ L S θ ψ h).comp (Algebra.TensorProduct.map
          (K.1.val : K.1 →ₐ[k₀] L) (AlgHom.id k₀ S)).toRingHom =
          tensLift k₀ K.1 S (θ.comp (algebraMap K.1 L)) ψ
            (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h) := by
        refine tensLift_unique k₀ K.1 S _ ψ _ _ ?_ ?_
        · ext c
          simp [tensLift]
        · ext c
          simp [tensLift]
      exact congrArg (fun m => Spec.map (CommRingCat.ofHom m)) hring
  refine ⟨K.1, hle, le_sup_right.trans hmK, K.2, σ₂, ?_, hcore⟩
  exact isMonHom_of_evalSch_mul σ₂ (fun θ ψ h y z =>
    evalSch_mul_spread k₀ L S J k₁₀ K.1 hle B₀ σ σ₂ hcore θ ψ h y z)

/-- **(S3 core)**.  -/
theorem spread_hom_core [Algebra.IsAlgebraic k₀ L] [LocallyOfFinitePresentation J.hom]
    [Algebra.FiniteType k₀ S]
    (k₁₀ : IntermediateField k₀ L) [FiniteDimensional k₀ k₁₀]
    (B₀ : Over (Spec (CommRingCat.of k₁₀))) [GrpObj B₀] [QuasiCompact B₀.hom]
    [QuasiSeparated B₀.hom]
    (σ : Bbc k₀ L S (BbcG (algebraMap k₁₀ L) B₀) ⟶ Jbc k₀ L S J) [IsMonHom σ] :
    ∃ (k₂ : IntermediateField k₀ L) (hle : k₁₀ ≤ k₂) (_ : FiniteDimensional k₀ k₂)
      (σ₂ : Bbc k₀ k₂ S (BbcG (IntermediateField.inclusion hle).toRingHom B₀) ⟶
        Jbc k₀ k₂ S J) (_ : IsMonHom σ₂),
      ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₀ (θ.comp (algebraMap k₁₀ L))),
        evalSch k₀ L S J _ σ θ ψ h (pullLift (algebraMap k₁₀ L) B₀ θ rfl x) =
          evalSch k₀ k₂ S J _ σ₂ (θ.comp (algebraMap k₂ L)) ψ
            (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h)
            (pullLift (IntermediateField.inclusion hle).toRingHom B₀ (θ.comp (algebraMap k₂ L))
              (by rw [RingHom.comp_assoc]; rfl) x) := by
  haveI : FiniteDimensional k₀ (⊥ : IntermediateField k₀ L) := inferInstance
  obtain ⟨k₂, hle, _, hfd, σ₂, hσ₂, h⟩ := spread_hom_core_ge k₀ L S J k₁₀ ⊥ B₀ σ
  exact ⟨k₂, hle, hfd, σ₂, hσ₂, h⟩

end KLOS.Descent

end
