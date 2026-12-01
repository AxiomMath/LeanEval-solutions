module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.HcFinitePushforward

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The square cover `y² = x` of `𝔾_m` is `𝔾_m`

For `G = X 0 ∈ k[x]`, `U_G = 𝔾_m = Spec k[x, x⁻¹]` and the Kummer cover `Y = Spec k[x^{±1}][y]/(y²-x)`
is isomorphic to `𝔾_m` via `x ↦ y` (inverse `y ↦ x`, `x ↦ x²`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace ChowlaDraft.GmSquare

variable (k : Type u) [Field k]

/-- `k[x, x⁻¹]`. -/
abbrev A := PrincipalOpenRing k 1 (X 0 : MvPolynomial (Fin 1) k)

/-- `x ∈ k[x, x⁻¹]`. -/
abbrev xA : A k := algebraMap (MvPolynomial (Fin 1) k) (A k) (X 0)

/-- The double cover ring `k[x^{±1}][y]/(y² - x)`. -/
abbrev B := QuadraticCover.Ring (xA k)

lemma isUnit_xA : IsUnit (xA k) := IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_root : IsUnit (AdjoinRoot.root (QuadraticCover.poly (xA k))) := by
  have h : IsUnit (algebraMap (A k) (B k) (xA k)) := (isUnit_xA k).map _
  rw [← QuadraticCover.root_sq] at h
  exact (isUnit_pow_iff (by norm_num)).1 h

/-- `k[x^{±1}] → k[x^{±1}][y]/(y²-x)`, `x ↦ y`. -/
def fwd : A k →ₐ[k] B k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
    (f := (MvPolynomial.aeval fun _ => AdjoinRoot.root (QuadraticCover.poly (xA k)) :
      MvPolynomial (Fin 1) k →ₐ[k] B k)) (by
      rintro ⟨y, n, rfl⟩
      simpa using (isUnit_root k).pow n)

/-- `k[x^{±1}] → k[x^{±1}]`, `x ↦ x²`. -/
def sq : A k →ₐ[k] A k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
    (f := (MvPolynomial.aeval fun _ => xA k ^ 2 :
      MvPolynomial (Fin 1) k →ₐ[k] A k)) (by
      rintro ⟨y, n, rfl⟩
      simpa using ((isUnit_xA k).pow 2).pow n)

lemma fwd_xA : fwd k (xA k) = AdjoinRoot.root (QuadraticCover.poly (xA k)) := by
  simp [fwd, xA, IsLocalization.liftAlgHom_apply]

lemma sq_xA : sq k (xA k) = xA k ^ 2 := by
  simp [sq, xA]

/-- `k[x^{±1}][y]/(y²-x) → k[x^{±1}]`, `y ↦ x`, `x ↦ x²`. -/
def bwd : B k →+* A k :=
  AdjoinRoot.lift (sq k).toRingHom (xA k) (by
    simp [QuadraticCover.poly, sq_xA])

lemma bwd_of (a : A k) : bwd k (AdjoinRoot.of _ a) = sq k a := by
  simp [bwd]

lemma bwd_root : bwd k (AdjoinRoot.root _) = xA k := by simp [bwd]

lemma bwd_algebraMap (c : k) : bwd k (algebraMap k (B k) c) = algebraMap k (A k) c := by
  rw [IsScalarTower.algebraMap_apply k (A k) (B k)]
  rw [show algebraMap (A k) (B k) = AdjoinRoot.of _ from rfl, bwd_of]
  exact (sq k).commutes c

/-- `bwd` as a `k`-algebra map. -/
def bwdAlg : B k →ₐ[k] A k := { bwd k with commutes' := bwd_algebraMap k }

lemma bwd_fwd : (bwdAlg k).comp (fwd k) = AlgHom.id k (A k) := by
  refine IsLocalization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
    (MvPolynomial.algHom_ext (fun i => ?_))
  have : i = 0 := Subsingleton.elim _ _
  subst this
  show bwd k (fwd k (xA k)) = xA k
  rw [fwd_xA, bwd_root]

lemma fwd_bwd : (fwd k).toRingHom.comp (bwd k) = RingHom.id (B k) := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    have h : (fwd k).comp (sq k) = IsScalarTower.toAlgHom k (A k) (B k) := by
      refine IsLocalization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
        (MvPolynomial.algHom_ext (fun i => ?_))
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show fwd k (sq k (xA k)) = algebraMap (A k) (B k) (xA k)
      rw [sq_xA, map_pow, fwd_xA, QuadraticCover.root_sq]
    show fwd k (bwd k (AdjoinRoot.of _ a)) = AdjoinRoot.of _ a
    rw [bwd_of]
    exact congrArg (fun f => f a) h
  · simp [bwd_root, fwd_xA]

/-- `fwd` is a `k`-algebra isomorphism `k[x^{±1}] ≃ k[x^{±1}][y]/(y²-x)`. -/
def equiv : A k ≃ₐ[k] B k :=
  AlgEquiv.ofAlgHom (fwd k) (bwdAlg k) (AlgHom.ext fun b => by
      exact congrArg (fun f => f b) (fwd_bwd k)) (bwd_fwd k)

open Stacks.EtaleCohomology in
/-- The scheme isomorphism `Y = Spec k[x^{±1}][y]/(y²-x) ⟶ 𝔾_m`, `x ↦ y`. -/
def sigma : Spec (.of (B k)) ⟶ Spec (.of (A k)) :=
  Spec.map (CommRingCat.ofHom (equiv k).toRingEquiv.toRingHom)

instance : IsIso (sigma k) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso (equiv k).toRingEquiv).hom))

open Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **`H^i_c(𝔾_m, π_*π⁻¹Λ) ≅ H^i_c(𝔾_m, Λ)`** for the double cover `π : y² = x`. -/
theorem nonempty_Hc_pushforwardConst (hk : ringChar k ≠ 2) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k
        (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
          (Spec.map (CommRingCat.ofHom (algebraMap (A k) (B k))))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (Spec.map (CommRingCat.ofHom (algebraMap (A k) (B k))))).obj
            (Kummer.constSheaf ℓ (Kummer.U k (X 0 : MvPolynomial (Fin 1) k)))))) ≃ₗ[ZMod ℓ]
      (compactlySupportedCohomologyGroup.{u, 0} k
        (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (Kummer.constSheaf ℓ (Kummer.U k (X 0 : MvPolynomial (Fin 1) k))))) := by
  set G : MvPolynomial (Fin 1) k := X 0
  set π : Spec (.of (B k)) ⟶ Spec (.of (A k)) := Spec.map (CommRingCat.ofHom (algebraMap (A k) (B k)))
  have : IsFinite π := QuadraticCover.isFinite_coverHom (xA k)
  have : Etale π := QuadraticCover.etale_coverHom (Kummer.isUnit_two k G hk) (Kummer.isUnit_G G)
  obtain ⟨jY⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (π ≫ Kummer.toSpec G)
  obtain ⟨e₁⟩ := nonempty_Hc_directImage_equiv π (Kummer.toSpec G) (Kummer.compactification k G)
    jY ℓ ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) π).obj (Kummer.constSheaf ℓ (Kummer.U k G))) i
  have hf : sigma k ≫ Kummer.toSpec G = π ≫ Kummer.toSpec G := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (equiv k).commutes a
  obtain ⟨e₂⟩ := Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ
    (Fact.out : ℓ.Prime).pos (sigma k) (Kummer.toSpec G) (π ≫ Kummer.toSpec G) hf
    (Kummer.compactification k G) jY (Kummer.constSheaf ℓ (Kummer.U k G))
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) π).obj (Kummer.constSheaf ℓ (Kummer.U k G)))
    (((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (sigma k)).app _) ≪≫
      ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) π).app _).symm) i
  exact ⟨e₁.symm.trans e₂.symm.toLinearEquiv⟩

end ChowlaDraft.GmSquare
