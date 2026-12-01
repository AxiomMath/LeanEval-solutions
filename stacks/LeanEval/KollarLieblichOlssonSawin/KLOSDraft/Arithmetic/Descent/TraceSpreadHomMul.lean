module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMono
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaProof

set_option maxSynthPendingDepth 3

/-!
# (S3 core) multiplicativity of `evalSch σ₂` from that of `σ` and the comparison `hcore`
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
  (k₁₀ : IntermediateField k₀ L) (K₂ : IntermediateField k₀ L) (hle : k₁₀ ≤ K₂)
  (B₀ : Over (Spec (CommRingCat.of k₁₀))) [GrpObj B₀]

theorem evalSch_mul_spread
    (σ : Bbc k₀ L S (BbcG (algebraMap k₁₀ L) B₀) ⟶ Jbc k₀ L S J) [IsMonHom σ]
    (σ₂ : Bbc k₀ K₂ S (BbcG (IntermediateField.inclusion hle).toRingHom B₀) ⟶ Jbc k₀ K₂ S J)
    (hcore : ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₀ (θ.comp (algebraMap k₁₀ L))),
        evalSch k₀ L S J _ σ θ ψ h (pullLift (algebraMap k₁₀ L) B₀ θ rfl x) =
          evalSch k₀ K₂ S J _ σ₂ (θ.comp (algebraMap K₂ L)) ψ
            (by rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h)
            (pullLift (IntermediateField.inclusion hle).toRingHom B₀ (θ.comp (algebraMap K₂ L))
              (by rw [RingHom.comp_assoc]; rfl) x))
    {R : Type u} [CommRing R] (θ : K₂ →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ K₂) = ψ.comp (algebraMap k₀ S))
    (y z : PtsAt (BbcG (IntermediateField.inclusion hle).toRingHom B₀) θ) :
    evalSch k₀ K₂ S J _ σ₂ θ ψ h (y * z) =
      evalSch k₀ K₂ S J _ σ₂ θ ψ h y * evalSch k₀ K₂ S J _ σ₂ θ ψ h z := by
  letI : Algebra K₂ R := θ.toAlgebra
  let ρ : R →+* R ⊗[K₂] L := Algebra.TensorProduct.includeLeftRingHom
  let θ' : L →+* R ⊗[K₂] L := (Algebra.TensorProduct.includeRight : L →ₐ[K₂] R ⊗[K₂] L).toRingHom
  let ψ' : S →+* R ⊗[K₂] L := ρ.comp ψ
  have hθρ : θ'.comp (algebraMap K₂ L) = ρ.comp θ := by
    ext c
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := K₂) (A := R) (B := L) c).symm
  have h' : θ'.comp (algebraMap k₀ L) = ψ'.comp (algebraMap k₀ S) := by
    ext c
    have e1 := RingHom.congr_fun hθρ (algebraMap k₀ K₂ c)
    have e2 := RingHom.congr_fun h c
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [IsScalarTower.algebraMap_apply k₀ K₂ L c, e1, e2]
    rfl
  have hx : ρ.comp (θ.comp (IntermediateField.inclusion hle).toRingHom) = θ'.comp (algebraMap k₁₀ L) := by
    have : θ'.comp (algebraMap k₁₀ L) =
        (θ'.comp (algebraMap K₂ L)).comp (IntermediateField.inclusion hle).toRingHom := rfl
    rw [this, hθρ]; rfl
  have key : ∀ x : PtsAt B₀ (θ.comp (IntermediateField.inclusion hle).toRingHom),
      PtsAt.map J ρ rfl (evalSch k₀ K₂ S J _ σ₂ θ ψ h (pullLift (IntermediateField.inclusion hle).toRingHom B₀ θ rfl x)) =
        evalSch k₀ L S J _ σ θ' ψ' h' (pullLift (algebraMap k₁₀ L) B₀ θ' rfl
          (PtsAt.map B₀ ρ hx x)) := by
    intro x
    have hθ'' : ρ.comp θ = θ'.comp (algebraMap K₂ L) := hθρ.symm
    have h'' : (θ'.comp (algebraMap K₂ L)).comp (algebraMap k₀ K₂) = ψ'.comp (algebraMap k₀ S) := by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]; exact h'
    have e1 := hcore θ' ψ' h' (PtsAt.map B₀ ρ hx x)
    have e2 := evalSch_nat k₀ K₂ S J (BbcG (IntermediateField.inclusion hle).toRingHom B₀) σ₂ θ ψ h ρ
      (θ'.comp (algebraMap K₂ L)) ψ' hθ'' rfl h''
      (pullLift (IntermediateField.inclusion hle).toRingHom B₀ θ rfl x)
    have e3 := pullLift_map (IntermediateField.inclusion hle).toRingHom B₀ θ rfl ρ
      (θ'.comp (algebraMap K₂ L)) hθ'' _ rfl hx x
    exact e2.symm.trans ((congrArg (evalSch k₀ K₂ S J _ σ₂ (θ'.comp (algebraMap K₂ L)) ψ' h'')
      e3.symm).trans e1.symm)
  have hy : ∀ y : PtsAt (BbcG (IntermediateField.inclusion hle).toRingHom B₀) θ, y = pullLift (IntermediateField.inclusion hle).toRingHom B₀ θ rfl (pullProj (IntermediateField.inclusion hle).toRingHom B₀ θ rfl y) :=
    fun y => (pullLift_pullProj (IntermediateField.inclusion hle).toRingHom B₀ θ rfl y).symm
  rw [hy y, hy z, ← pullLift_mul]
  refine ptsMap_tensor_injective K₂ R L J ψ ?_
  rw [map_mul, key, key, key, map_mul, pullLift_mul, evalSch_mul]

theorem evalOmega_congr_omega {K T R : Type u} [CommRing K] [CommRing T] [CommRing R]
    {S' : Type u} [CommRing S'] (i : K →+* T) (j : S' →+* T)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] (J' : Over (Spec (CommRingCat.of S')))
    [GrpObj J'] (σ : BbcG i A ⟶ BbcG j J') (ω ω' : T →+* R) (e : ω = ω') {θ : K →+* R}
    (hθ : ω.comp i = θ) (hθ' : ω'.comp i = θ) {ψ : S' →+* R} (hψ : ω.comp j = ψ)
    (hψ' : ω'.comp j = ψ) (y : PtsAt A θ) :
    evalOmega i j A J' σ ω hθ hψ y = evalOmega i j A J' σ ω' hθ' hψ' y := by
  subst e; rfl

variable {k₀ L S J}

/-- A morphism `σ₂ : A_{K⊗S} ⟶ J_{K⊗S}` whose evaluation on points is multiplicative is a
monoid homomorphism. -/
theorem isMonHom_of_evalSch_mul {K : Type u} [Field K] [Algebra k₀ K]
    {A : Over (Spec (CommRingCat.of K))} [GrpObj A] (σ : Bbc k₀ K S A ⟶ Jbc k₀ K S J)
    (hmul : ∀ {R : Type u} [CommRing R] (θ : K →+* R) (ψ : S →+* R)
      (h : θ.comp (algebraMap k₀ K) = ψ.comp (algebraMap k₀ S)) (y z : PtsAt A θ),
      evalSch k₀ K S J A σ θ ψ h (y * z) =
        evalSch k₀ K S J A σ θ ψ h y * evalSch k₀ K S J A σ θ ψ h z) :
    IsMonHom σ := by
  have hρ : ∀ (R : Type u) [CommRing R] (ω : K ⊗[k₀] S →+* R) (x : PtsAt (Bbc k₀ K S A) ω),
      x ≫ σ = pullLift _ J ω rfl (evalSch k₀ K S J A σ
        (ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)))
        (ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom)
        (etaCompat k₀ K S ω) (pullProj _ A ω rfl x)) := by
    intro R _ ω x
    have : evalSch k₀ K S J A σ (ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)))
        (ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom) (etaCompat k₀ K S ω)
        (pullProj _ A ω rfl x) = pullProj _ J ω rfl (x ≫ σ) := by
      unfold evalSch
      rw [evalOmega_congr_omega _ _ A J σ _ ω
        (tensLift_unique k₀ K S _ _ (etaCompat k₀ K S ω) ω rfl rfl).symm]
      · unfold evalOmega
        rw [pullLift_pullProj]
      · rfl
    rw [this, pullLift_pullProj]
  refine isMonHom_of_pts σ (fun R _ ω x => x ≫ σ) (fun R _ ω x => rfl) ?_ ?_
  · intro R _ ω
    show (1 : PtsAt (Bbc k₀ K S A) ω) ≫ σ = 1
    rw [hρ, pullProj_one]
    have h1 := hmul (ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)))
      (ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom) (etaCompat k₀ K S ω) 1 1
    rw [mul_one] at h1
    have h2 : evalSch k₀ K S J A σ (ω.comp (Algebra.TensorProduct.includeLeftRingHom (R := k₀)))
        (ω.comp (Algebra.TensorProduct.includeRight (R := k₀)).toRingHom) (etaCompat k₀ K S ω) 1
        = 1 := by
      exact (mul_eq_left.mp h1.symm)
    rw [h2, pullLift_one]
  · intro R _ ω x y
    show (x * y) ≫ σ = (x ≫ σ) * (y ≫ σ)
    rw [hρ (x := x * y), hρ (x := x), hρ (x := y), pullProj_mul, hmul, pullLift_mul]

end KLOS.Descent

end
