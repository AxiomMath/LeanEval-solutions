module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Block-matrix criterion for linearity over a ring

For `K`-linear maps `f : M →ₗ[K] N` between modules that are also modules over a ring `R`, we
define `IsLin R f` (`f` commutes with the `R`-action) and prove that a `K`-linear endomorphism of a
product `Π i, T i` is `R`-linear iff all its block components are.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

section

variable (R : Type*) [Ring R] {K : Type*} [Field K]
  {M N : Type*} [AddCommGroup M] [Module K M] [Module R M]
  [AddCommGroup N] [Module K N] [Module R N]

/-- A `K`-linear map commutes with the action of `R`. -/
def IsLin (f : M →ₗ[K] N) : Prop := ∀ (r : R) (m : M), f (r • m) = r • f m

end

variable {R : Type*} [Ring R] {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module R (T i)]
  [∀ i, SMulCommClass R K (T i)]

theorem isLin_pi_iff (g : (Π i, T i) →ₗ[K] (Π i, T i)) :
    IsLin R g ↔ ∀ i j, IsLin R ((LinearMap.proj i).comp (g.comp (LinearMap.single K T j))) := by
  constructor
  · intro hg i j r t
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
    have : Pi.single j (r • t) = r • (Pi.single j t : Π i, T i) := by
      ext k; by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [this, hg]; rfl
  · intro h r x
    funext i
    have hx : ∀ y : Π i, T i, y = ∑ j, Pi.single j (y j) := fun y => (Finset.univ_sum_single y).symm
    have key : ∀ y : Π i, T i, g y i = ∑ j,
        ((LinearMap.proj i).comp (g.comp (LinearMap.single K T j))) (y j) := by
      intro y
      conv_lhs => rw [hx y]
      simp [map_sum]
    show g (r • x) i = r • g x i
    rw [key, key]
    simp only [Pi.smul_apply, h i _ r, Finset.smul_sum]


theorem isLin_conj_pi_iff {R' : Type*} [Ring R'] {T' : ι → Type*} [∀ i, AddCommGroup (T' i)]
    [∀ i, Module K (T' i)] [∀ i, Module R' (T' i)] [∀ i, SMulCommClass R' K (T' i)]
    (ψ : ∀ i, T i ≃ₗ[K] T' i)
    (hψ : ∀ i j (h : T j →ₗ[K] T i), IsLin R h ↔
      IsLin R' ((ψ i).toLinearMap ∘ₗ h ∘ₗ (ψ j).symm.toLinearMap))
    (g : (Π i, T i) →ₗ[K] (Π i, T i)) :
    IsLin R g ↔ IsLin R' ((LinearEquiv.piCongrRight ψ).conj g) := by
  rw [isLin_pi_iff, isLin_pi_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [hψ]
  have : (LinearMap.proj i).comp (((LinearEquiv.piCongrRight ψ).conj g).comp
      (LinearMap.single K T' j)) = (ψ i).toLinearMap ∘ₗ
        ((LinearMap.proj i).comp (g.comp (LinearMap.single K T j))) ∘ₗ (ψ j).symm.toLinearMap := by
    ext t
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe]
    have e1 : (LinearEquiv.piCongrRight ψ).symm (Pi.single j t) =
        Pi.single j ((ψ j).symm t) := by
      funext k
      show (ψ k).symm ((Pi.single j t : Π i, T' i) k) = _
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [e1]
    rfl
  rw [this]

end NikolovSegal.MS.PSL.CommClasses
