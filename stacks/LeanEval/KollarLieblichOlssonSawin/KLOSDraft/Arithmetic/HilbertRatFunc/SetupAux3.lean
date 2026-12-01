module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# The ring `A[ζ][1/s]` inside `N`

For `ζ ∈ N` integral over an integrally closed domain `A ⊆ N` and `s ∈ A` nonzero, the localization
`(A[Z]/(minpoly A ζ))[1/s]` embeds into `N`; its image `ringS` is the `A`-subalgebra `A[ζ, 1/s]`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

variable {A N : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field N] [Algebra A N]

/-- `A[Z]/(minpoly A ζ) → N`, `Z ↦ ζ`. -/
abbrev rootMap (ζ : N) : AdjoinRoot (minpoly A ζ) →ₐ[A] N :=
  AdjoinRoot.liftAlgHom (minpoly A ζ) (Algebra.ofId A N) ζ
    (show eval₂ (Algebra.ofId A N : A →+* N) ζ (minpoly A ζ) = 0 from minpoly.aeval A ζ)

theorem rootMap_mk (ζ : N) (q : A[X]) : rootMap (A := A) ζ (AdjoinRoot.mk _ q) = aeval ζ q := by
  exact (AdjoinRoot.liftAlgHom_mk _ _ _ _ q).trans rfl

theorem rootMap_injective (hA : Function.Injective (algebraMap A N)) {ζ : N}
    (hint : IsIntegral A ζ) : Function.Injective (rootMap (A := A) ζ) := by
  haveI : Module.IsTorsionFree A N := Module.isTorsionFree_iff_algebraMap_injective.2 hA
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [rootMap_mk] at hx
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hint hx)


/-- The localization `(A[Z]/(minpoly A ζ))[1/s]`. -/
abbrev LocR (ζ : N) (s : A) := Localization.Away (algebraMap A (AdjoinRoot (minpoly A ζ)) s)

theorem rootMap_isUnit (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    ∀ y : Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s),
      IsUnit (rootMap (A := A) ζ y) := by
  rintro ⟨_, n, rfl⟩
  simp only [map_pow, AlgHom.commutes]
  exact (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hA).2 hs)).pow n

/-- The map `(A[Z]/(minpoly A ζ))[1/s] → N`. -/
def locMap (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    LocR ζ s →ₐ[A] N :=
  IsLocalization.liftAlgHom (rootMap_isUnit hA ζ hs)

/-- The ring `A[ζ, 1/s] ⊆ N`, as the image of `locMap`. -/
abbrev ringS (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    Subalgebra A N :=
  (locMap hA ζ hs).range

variable (hA : Function.Injective (algebraMap A N)) {ζ : N} {s : A} (hs : s ≠ 0)

theorem locMap_algebraMap (x : AdjoinRoot (minpoly A ζ)) :
    locMap hA ζ hs (algebraMap _ (LocR ζ s) x) = rootMap ζ x := by
  rw [locMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem locMap_injective (hint : IsIntegral A ζ) : Function.Injective (locMap hA ζ hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s)) z
  have h := congrArg (locMap hA ζ hs) (IsLocalization.mk'_spec (LocR ζ s) x y)
  rw [map_mul, hz, zero_mul, locMap_algebraMap] at h
  have hx : x = 0 := rootMap_injective hA hint (by rw [← h, map_zero])
  rw [hx]
  exact IsLocalization.mk'_zero _


theorem zeta_mem_ringS : ζ ∈ ringS hA ζ hs := by
  refine ⟨algebraMap (AdjoinRoot (minpoly A ζ)) (LocR ζ s) (AdjoinRoot.root _), ?_⟩
  change locMap hA ζ hs _ = _
  rw [locMap_algebraMap]
  simp [rootMap]

theorem inv_mem_ringS : (algebraMap A N s)⁻¹ ∈ ringS hA ζ hs := by
  refine ⟨IsLocalization.Away.invSelf (algebraMap A (AdjoinRoot (minpoly A ζ)) s), ?_⟩
  have h := congrArg (locMap hA ζ hs)
    (IsLocalization.Away.mul_invSelf (S := LocR ζ s) (algebraMap A (AdjoinRoot (minpoly A ζ)) s))
  rw [map_mul, map_one, locMap_algebraMap, AlgHom.commutes] at h
  change locMap hA ζ hs _ = _
  exact (eq_inv_of_mul_eq_one_right h)

theorem adjoin_le_ringS : Algebra.adjoin A {ζ} ≤ ringS hA ζ hs :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (zeta_mem_ringS hA hs))

theorem mem_ringS_of_mul_mem {γ : N} (h : algebraMap A N s * γ ∈ Algebra.adjoin A {ζ}) :
    γ ∈ ringS hA ζ hs := by
  have := Subalgebra.mul_mem _ (inv_mem_ringS hA hs) (adjoin_le_ringS hA hs h)
  rwa [← mul_assoc, inv_mul_cancel₀ ((map_ne_zero_iff _ hA).2 hs), one_mul] at this

theorem exists_pow_mul_mem_adjoin {x : N} (hx : x ∈ ringS hA ζ hs) :
    ∃ n : ℕ, algebraMap A N s ^ n * x ∈ Algebra.adjoin A {ζ} := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨⟨y, m⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s)) z
  obtain ⟨n, hn⟩ := m.2
  refine ⟨n, ?_⟩
  have h := congrArg (locMap hA ζ hs) (IsLocalization.mk'_spec (LocR ζ s) y m)
  rw [map_mul, locMap_algebraMap, locMap_algebraMap, ← hn, map_pow, AlgHom.commutes] at h
  change _ * locMap hA ζ hs (IsLocalization.mk' (LocR ζ s) y m) ∈ _
  rw [mul_comm, h]
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    rw [rootMap_mk]
    exact aeval_mem_adjoin_singleton A ζ

theorem map_mem_ringS (σ : N →ₐ[A] N) (hσ : σ ζ ∈ ringS hA ζ hs) {x : N}
    (hx : x ∈ ringS hA ζ hs) : σ x ∈ ringS hA ζ hs := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_adjoin hA hs hx
  have h1 : σ (algebraMap A N s ^ n * x) ∈ ringS hA ζ hs := by
    have : Algebra.adjoin A {ζ} ≤ (ringS hA ζ hs).comap σ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hσ)
    exact this hn
  rw [map_mul, map_pow, AlgHom.commutes] at h1
  have := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (inv_mem_ringS hA hs) n) h1
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ((map_ne_zero_iff _ hA).2 hs), one_pow,
    one_mul] at this

/-- An automorphism of `N` preserving a subalgebra restricts to it. -/
def restrictEquiv (S : Subalgebra A N) (σ : N ≃ₐ[A] N) (h : ∀ x ∈ S, σ x ∈ S)
    (h' : ∀ x ∈ S, σ.symm x ∈ S) : S ≃ₐ[A] S where
  toFun x := ⟨σ x.1, h x.1 x.2⟩
  invFun x := ⟨σ.symm x.1, h' x.1 x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)
  commutes' a := Subtype.ext (σ.commutes a)

theorem restrictEquiv_apply (S : Subalgebra A N) (σ : N ≃ₐ[A] N) (h : ∀ x ∈ S, σ x ∈ S)
    (h' : ∀ x ∈ S, σ.symm x ∈ S) (x : S) : (restrictEquiv S σ h h' x : N) = σ x.1 := rfl

end KLOS.HilbertRatFunc

end
