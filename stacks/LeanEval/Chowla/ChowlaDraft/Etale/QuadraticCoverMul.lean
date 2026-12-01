module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Etale.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Multiplicativity of the quadratic (Kummer double cover) character

For units `G₁ G₂` of `A` (with `2` a unit), the quadratic character of `π₁(Spec A, x̄)` attached
to `G₁ G₂` is the product of those attached to `G₁` and `G₂`; in particular it is trivial for a
square.

The proof is at the torsor level: the finite étale cover `W = Spec (A[y₁]/(y₁²-G₁) ⊗ A[y₂]/(y₂²-G₂))`
maps to the three covers `Y² = G₁`, `Y² = G₂`, `Y² = G₁G₂` (the last by `Y ↦ y₁ y₂`); since `π₁`
acts on fibres naturally, the action on a point of `W` is read off from its two projections.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.Frobenius Stacks.EtaleCohomology
  TensorProduct

universe u

namespace ChowlaDraft.QuadraticCover

section Product

variable {A : Type u} [CommRing A] {G₁ G₂ : A} (h2 : IsUnit (2 : A))
  (hG₁ : IsUnit G₁) (hG₂ : IsUnit G₂)

/-- The tensor product of the two double-cover algebras. -/
abbrev TensorRing (G₁ G₂ : A) := Ring G₁ ⊗[A] Ring G₂

include h2 hG₁ hG₂ in
/-- The tensor product `A[√G₁] ⊗_A A[√G₂]` is étale over `A`. -/
lemma etale_tensorRing : Algebra.Etale A (TensorRing G₁ G₂) := by
  haveI := etale_ring h2 hG₁
  haveI := etale_ring h2 hG₂
  haveI : Algebra.Etale (Ring G₁) (TensorRing G₁ G₂) := inferInstance
  exact Algebra.Etale.comp A (Ring G₁) (TensorRing G₁ G₂)

/-- The product cover `Spec (A[y₁]/(y₁²-G₁) ⊗ A[y₂]/(y₂²-G₂))`. -/
def prodCover : FiniteEtaleOver (Spec (.of A)) :=
  haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap A (TensorRing G₁ G₂)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    haveI := etale_tensorRing h2 hG₁ hG₂
    exact RingHom.etale_algebraMap.2 inferInstance
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (TensorRing G₁ G₂)))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap A (TensorRing G₁ G₂))))
    ⟨inferInstance, inferInstance⟩

/-- Projection `W → (Y² = G₁)`. -/
def projL : prodCover h2 hG₁ hG₂ ⟶ cover G₁ h2 hG₁ :=
  MorphismProperty.Over.homMk
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      Ring G₁ →ₐ[A] TensorRing G₁ G₂).toRingHom)) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
    (CommRingCat.hom_ext (RingHom.ext fun x => (Algebra.TensorProduct.includeLeft : Ring G₁ →ₐ[A] TensorRing G₁ G₂).commutes x))))

/-- Projection `W → (Y² = G₂)`. -/
def projR : prodCover h2 hG₁ hG₂ ⟶ cover G₂ h2 hG₂ :=
  MorphismProperty.Over.homMk
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      Ring G₂ →ₐ[A] TensorRing G₁ G₂).toRingHom)) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
    (CommRingCat.hom_ext (RingHom.ext fun x => (Algebra.TensorProduct.includeRight : Ring G₂ →ₐ[A] TensorRing G₁ G₂).commutes x))))

end Product

section MulAlg

variable {A : Type u} [CommRing A]

/-- The algebra map `A[Y]/(Y²-G₁G₂) → R₁ ⊗ R₂`, `Y ↦ y₁ ⊗ y₂`. -/
def mulAlg (G₁ G₂ : A) : Ring (G₁ * G₂) →ₐ[A] TensorRing G₁ G₂ :=
  AdjoinRoot.liftAlgHom (poly (G₁ * G₂)) (Algebra.ofId A (TensorRing G₁ G₂))
    (AdjoinRoot.root (poly G₁) ⊗ₜ[A] AdjoinRoot.root (poly G₂)) (by
    change eval₂ _ _ (Polynomial.X ^ 2 - C (G₁ * G₂)) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, Algebra.TensorProduct.tmul_pow,
      root_sq, root_sq]
    show algebraMap A (Ring G₁) G₁ ⊗ₜ[A] algebraMap A (Ring G₂) G₂ = _
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← smul_tmul', tmul_smul,
      smul_smul]
    show _ = algebraMap A (TensorRing G₁ G₂) (G₁ * G₂)
    rw [Algebra.algebraMap_eq_smul_one]
    rfl)

/-- The multiplication algebra map `A[√(G₁G₂)] → A[√G₁] ⊗ A[√G₂]` sends the root to the product of the roots. -/
@[simp] lemma mulAlg_root (G₁ G₂ : A) :
    mulAlg G₁ G₂ (AdjoinRoot.root (poly (G₁ * G₂))) =
      AdjoinRoot.root (poly G₁) ⊗ₜ[A] AdjoinRoot.root (poly G₂) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

end MulAlg

section Product

variable {A : Type u} [CommRing A] {G₁ G₂ : A}

/-- Projection `W → (Y² = G₁G₂)`. -/
def projP (h2 : IsUnit (2 : A)) (hG₁ : IsUnit G₁) (hG₂ : IsUnit G₂) :
    prodCover h2 hG₁ hG₂ ⟶ cover (G₁ * G₂) h2 (hG₁.mul hG₂) :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (mulAlg G₁ G₂).toRingHom)) ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
    (CommRingCat.hom_ext (RingHom.ext fun x => (mulAlg G₁ G₂).commutes x))))

end Product

section Fibre

variable {A : Type u} [CommRing A] {G₁ G₂ : A} (h2 : IsUnit (2 : A))
  (hG₁ : IsUnit G₁) (hG₂ : IsUnit G₂) {s : GeometricPoint (Spec (.of A))}

/-- The ring homomorphism `R₁ ⊗ R₂ → Ω` of a point of the fibre of the product cover. -/
def prodHom (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    CommRingCat.of (TensorRing G₁ G₂) ⟶ .of s.residueField :=
  Spec.preimage w.1

/-- Compatibility of the left projection of the product cover with fibre ring homomorphisms. -/
lemma prodHom_projL (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRingHom h2 hG₁ ((finiteEtaleFiberFunctor s).map (projL h2 hG₁ hG₂) w) =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
        Ring G₁ →ₐ[A] TensorRing G₁ G₂).toRingHom ≫ prodHom h2 hG₁ hG₂ w := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp]
  have h : Spec.map (prodHom h2 hG₁ hG₂ w) = w.1 := Spec.map_preimage _
  rw [h]
  rfl

/-- Compatibility of the right projection of the product cover with fibre ring homomorphisms. -/
lemma prodHom_projR (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRingHom h2 hG₂ ((finiteEtaleFiberFunctor s).map (projR h2 hG₁ hG₂) w) =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        Ring G₂ →ₐ[A] TensorRing G₁ G₂).toRingHom ≫ prodHom h2 hG₁ hG₂ w := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp]
  have h : Spec.map (prodHom h2 hG₁ hG₂ w) = w.1 := Spec.map_preimage _
  rw [h]
  rfl

/-- Compatibility of the projection to the cover of `G₁ G₂` with fibre ring homomorphisms. -/
lemma prodHom_projP (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRingHom h2 (hG₁.mul hG₂) ((finiteEtaleFiberFunctor s).map (projP h2 hG₁ hG₂) w) =
      CommRingCat.ofHom (mulAlg G₁ G₂).toRingHom ≫ prodHom h2 hG₁ hG₂ w := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp]
  have h : Spec.map (prodHom h2 hG₁ hG₂ w) = w.1 := Spec.map_preimage _
  rw [h]
  rfl

/-- The fibre root of the left projection is the image of `√G₁ ⊗ 1`. -/
lemma fiberRoot_projL (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRoot h2 hG₁ ((finiteEtaleFiberFunctor s).map (projL h2 hG₁ hG₂) w) =
      (prodHom h2 hG₁ hG₂ w).hom (AdjoinRoot.root (poly G₁) ⊗ₜ[A] 1) := by
  rw [fiberRoot, prodHom_projL]; rfl

/-- The fibre root of the right projection is the image of `1 ⊗ √G₂`. -/
lemma fiberRoot_projR (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRoot h2 hG₂ ((finiteEtaleFiberFunctor s).map (projR h2 hG₁ hG₂) w) =
      (prodHom h2 hG₁ hG₂ w).hom (1 ⊗ₜ[A] AdjoinRoot.root (poly G₂)) := by
  rw [fiberRoot, prodHom_projR]; rfl

/-- The fibre root of the cover of `G₁ G₂` is the product of the fibre roots of the covers of `G₁` and `G₂`. -/
lemma fiberRoot_projP (w : (finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) :
    fiberRoot h2 (hG₁.mul hG₂) ((finiteEtaleFiberFunctor s).map (projP h2 hG₁ hG₂) w) =
      fiberRoot h2 hG₁ ((finiteEtaleFiberFunctor s).map (projL h2 hG₁ hG₂) w) *
      fiberRoot h2 hG₂ ((finiteEtaleFiberFunctor s).map (projR h2 hG₁ hG₂) w) := by
  rw [fiberRoot_projL, fiberRoot_projR, ← map_mul, fiberRoot, prodHom_projP]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The fibre of the product cover at any geometric point is nonempty. -/
lemma nonempty_prodFiber (s : GeometricPoint (Spec (.of A))) :
    Nonempty ((finiteEtaleFiberFunctor s).obj (prodCover h2 hG₁ hG₂)) := by
  let φ0 : A →+* s.residueField := (Spec.preimage s.hom).hom
  letI : Algebra A s.residueField := φ0.toAlgebra
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A s.residueField G₁) (n := 2)
    (by norm_num)
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A s.residueField G₂) (n := 2)
    (by norm_num)
  let f₁ : Ring G₁ →ₐ[A] s.residueField := AdjoinRoot.liftAlgHom (poly G₁) (Algebra.ofId _ _) r₁ (by
    change eval₂ _ _ (Polynomial.X ^ 2 - C G₁) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr₁]
    simp)
  let f₂ : Ring G₂ →ₐ[A] s.residueField := AdjoinRoot.liftAlgHom (poly G₂) (Algebra.ofId _ _) r₂ (by
    change eval₂ _ _ (Polynomial.X ^ 2 - C G₂) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr₂]
    simp)
  let φ : TensorRing G₁ G₂ →ₐ[A] s.residueField := Algebra.TensorProduct.lift f₁ f₂ (fun _ _ => Commute.all _ _)
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ.toRingHom), ?_⟩⟩
  show Spec.map _ ≫ Spec.map _ = s.hom
  rw [← Spec.map_comp]
  conv_rhs => rw [← Spec.map_preimage s.hom]
  congr 1
  ext a
  exact φ.commutes a

end Fibre

section Main

variable {A : Type u} [CommRing A] {G₁ G₂ G H : A} (h2 : IsUnit (2 : A))
  (hG₁ : IsUnit G₁) (hG₂ : IsUnit G₂) [ConnectedSpace (Spec (.of A))]
  (x : GeometricPoint (Spec (.of A)))

/-- The action of the étale fundamental group on fibres commutes with morphisms of finite étale covers (functoriality of the fibre functor). -/
lemma smul_map [ConnectedSpace (Spec (.of A))] {s : GeometricPoint (Spec (.of A))} {Y Z : FiniteEtaleOver (Spec (.of A))}
    (σ : EtaleFundamentalGroup (Spec (.of A)) s) (f : Y ⟶ Z)
    (p : (finiteEtaleFiberFunctor s).obj Y) :
    σ • (finiteEtaleFiberFunctor s).map f p = (finiteEtaleFiberFunctor s).map f (σ • p) :=
  ConcreteCategory.congr_hom (σ.asIso.hom.naturality f) p

private lemma sign_mul_aux (a₁ a₂ : ZMod 2) :
    (if a₁ + a₂ = 0 then (1 : ℤ) else -1) = (if a₁ = 0 then 1 else -1) * (if a₂ = 0 then 1 else -1) := by
  revert a₁ a₂; decide

/-- The torsor characters are additive in `G`. -/
theorem toAdd_character_mul (p₁ : (finiteEtaleFiberFunctor x).obj (cover G₁ h2 hG₁))
    (p₂ : (finiteEtaleFiberFunctor x).obj (cover G₂ h2 hG₂))
    (p : (finiteEtaleFiberFunctor x).obj (cover (G₁ * G₂) h2 (hG₁.mul hG₂)))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    Multiplicative.toAdd ((torsorCover (G₁ * G₂) h2 (hG₁.mul hG₂)).character x p σ) =
      Multiplicative.toAdd ((torsorCover G₁ h2 hG₁).character x p₁ σ) +
      Multiplicative.toAdd ((torsorCover G₂ h2 hG₂).character x p₂ σ) := by
  obtain ⟨w⟩ := nonempty_prodFiber h2 hG₁ hG₂ x
  set a₁ := Multiplicative.toAdd ((torsorCover G₁ h2 hG₁).character x p₁ σ) with ha₁
  set a₂ := Multiplicative.toAdd ((torsorCover G₂ h2 hG₂).character x p₂ σ) with ha₂
  have e₁ := (torsorCover G₁ h2 hG₁).smul_eq_character x p₁ σ
    ((finiteEtaleFiberFunctor x).map (projL h2 hG₁ hG₂) w)
  have e₂ := (torsorCover G₂ h2 hG₂).smul_eq_character x p₂ σ
    ((finiteEtaleFiberFunctor x).map (projR h2 hG₁ hG₂) w)
  rw [← ha₁] at e₁
  rw [← ha₂] at e₂
  have r₁ := congrArg (fiberRoot h2 hG₁) e₁
  have r₂ := congrArg (fiberRoot h2 hG₂) e₂
  erw [smul_map] at r₁ r₂
  refine (torsorCover (G₁ * G₂) h2 (hG₁.mul hG₂)).character_eq_of_smul x p σ
    ((finiteEtaleFiberFunctor x).map (projP h2 hG₁ hG₂) w) ?_
  erw [smul_map]
  apply fiber_ext
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext y
    exact fiberRingHom_algebraMap h2 (hG₁.mul hG₂) _ _ y
  · have r₁' : fiberRoot h2 hG₁ ((finiteEtaleFiberFunctor x).map (projL h2 hG₁ hG₂) (σ • w)) =
        if a₁ = 0 then fiberRoot h2 hG₁ ((finiteEtaleFiberFunctor x).map (projL h2 hG₁ hG₂) w)
        else -fiberRoot h2 hG₁ ((finiteEtaleFiberFunctor x).map (projL h2 hG₁ hG₂) w) :=
      r₁.trans (fiberRoot_coverSign h2 hG₁ a₁ _)
    have r₂' : fiberRoot h2 hG₂ ((finiteEtaleFiberFunctor x).map (projR h2 hG₁ hG₂) (σ • w)) =
        if a₂ = 0 then fiberRoot h2 hG₂ ((finiteEtaleFiberFunctor x).map (projR h2 hG₁ hG₂) w)
        else -fiberRoot h2 hG₂ ((finiteEtaleFiberFunctor x).map (projR h2 hG₁ hG₂) w) :=
      r₂.trans (fiberRoot_coverSign h2 hG₂ a₂ _)
    have r₃ := fiberRoot_coverSign h2 (hG₁.mul hG₂) (a₁ + a₂)
      ((finiteEtaleFiberFunctor x).map (projP h2 hG₁ hG₂) w)
    refine Eq.trans (b := fiberRoot h2 (hG₁.mul hG₂)
      ((finiteEtaleFiberFunctor x).map (projP h2 hG₁ hG₂) (σ • w))) rfl (Eq.trans ?_ r₃.symm)
    rw [fiberRoot_projP, fiberRoot_projP, r₁', r₂']
    rcases zmod_two_cases a₁ with h | h <;> rcases zmod_two_cases a₂ with h' | h' <;>
      simp [h, h', show (1 + 1 : ZMod 2) = 0 from rfl]

/-- **Multiplicativity of the `±1`-valued quadratic character**: `ρ_{G₁G₂} = ρ_{G₁} ρ_{G₂}`. -/
theorem quadraticSign_mul (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticSign h2 (hG₁.mul hG₂) x σ = quadraticSign h2 hG₁ x σ * quadraticSign h2 hG₂ x σ := by
  have h := toAdd_character_mul h2 hG₁ hG₂ x (nonempty_fiber h2 hG₁ x).some
    (nonempty_fiber h2 hG₂ x).some (nonempty_fiber h2 (hG₁.mul hG₂) x).some σ
  have h' : (torsorCover (G₁ * G₂) h2 (hG₁.mul hG₂)).character x
        (nonempty_fiber h2 (hG₁.mul hG₂) x).some σ =
      (torsorCover G₁ h2 hG₁).character x (nonempty_fiber h2 hG₁ x).some σ *
      (torsorCover G₂ h2 hG₂).character x (nonempty_fiber h2 hG₂ x).some σ :=
    Multiplicative.toAdd.injective (by rw [h]; rfl)
  simp only [quadraticSign, MonoidHom.comp_apply]
  rw [h', map_mul]

/-- **Multiplicativity of the quadratic cover character** `ρ_{G₁G₂} = ρ_{G₁} ρ_{G₂}` (pointwise
product in `GL₁(ℚ_ℓ)`). -/
theorem quadraticCoverCharacter_mul (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticCoverCharacter h2 (hG₁.mul hG₂) x ℓ σ =
      quadraticCoverCharacter h2 hG₁ x ℓ σ * quadraticCoverCharacter h2 hG₂ x ℓ σ := by
  simp only [quadraticCoverCharacter, MonoidHom.comp_apply]
  rw [quadraticSign_mul h2 hG₁ hG₂ x σ, map_mul]

/-- The `±1`-valued quadratic character of a square `H * H` is trivial. -/
theorem quadraticSign_mul_self (hH : IsUnit H) (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticSign h2 (hH.mul hH) x σ = 1 := by
  rw [quadraticSign_mul h2 hH hH x σ, ← sq]
  exact quadraticSign_sq h2 hH x σ

/-- The quadratic cover character of a square is trivial. -/
theorem quadraticCoverCharacter_mul_self (hH : IsUnit H) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticCoverCharacter h2 (hH.mul hH) x ℓ σ = 1 := by
  simp only [quadraticCoverCharacter, MonoidHom.comp_apply]
  rw [quadraticSign_mul_self h2 x hH σ, map_one]

/-- More generally, `ρ_G = 1` whenever `G` is a square in `A`. -/
theorem quadraticCoverCharacter_of_isSquare (hG : IsUnit G) (hsq : IsSquare G) (ℓ : ℕ)
    [Fact ℓ.Prime] (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticCoverCharacter h2 hG x ℓ σ = 1 := by
  obtain ⟨H, rfl⟩ := hsq
  exact quadraticCoverCharacter_mul_self h2 x (isUnit_of_mul_isUnit_left hG) ℓ σ

/-- `ρ_{G²} = 1`. -/
theorem quadraticCoverCharacter_pow_two (hG : IsUnit G) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticCoverCharacter h2 (hG.pow 2) x ℓ σ = 1 :=
  quadraticCoverCharacter_of_isSquare h2 x (hG.pow 2) ⟨G, sq G⟩ ℓ σ

end Main

end ChowlaDraft.QuadraticCover
