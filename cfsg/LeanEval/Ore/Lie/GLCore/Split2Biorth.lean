module

public import LeanEval.Ore.Lie.GLCore.Split2Ext
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# split_two: the functionals `L` and the biorthogonal data `(Xm, Lm, Y, Z)`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

section
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Functionals `L : V → K³` with `L x_j = e_j`, vanishing on `E`, nonzero at `c, t ∉ E`. -/
theorem exists_functionals (x : Fin 3 → V) (E : Submodule K V) (c t : V)
    (hx : LinearIndependent K x) (hd : Disjoint (Submodule.span K (Set.range x)) E)
    (hc : c ∉ E) (ht : t ∉ E) :
    ∃ L : V →ₗ[K] (Fin 3 → K), (∀ j, L (x j) = Pi.single j 1) ∧ (∀ e ∈ E, L e = 0) ∧
      L c ≠ 0 ∧ L t ≠ 0 := by
  set W := Submodule.span K (Set.range x) with hW
  obtain ⟨C, hEC, hCW⟩ := hd.symm.exists_isCompl
  have hWC : IsCompl W C := hCW.symm
  let b := Module.Basis.span hx
  let L1 : V →ₗ[K] (Fin 3 → K) := b.equivFun.toLinearMap ∘ₗ (W.projectionOnto C hWC)
  have hxW : ∀ j, x j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hL1x : ∀ j, L1 (x j) = Pi.single j 1 := by
    intro j
    have h1 : W.projectionOnto C hWC (x j) = ⟨x j, hxW j⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hWC (hxW j)
    have h2 : b j = ⟨x j, hxW j⟩ := by simp [b, Module.Basis.span_apply]
    simp only [L1, LinearMap.comp_apply, h1, ← h2]
    ext i
    simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hL1C : ∀ v ∈ C, L1 v = 0 := by
    intro v hv
    have : W.projectionOnto C hWC v = 0 := Submodule.projectionOnto_apply_of_mem_right hWC hv
    simp [L1, this]
  have hL1W : ∀ w ∈ W, L1 w = 0 → w = 0 := by
    intro w hw h
    have h1 : W.projectionOnto C hWC w = ⟨w, hw⟩ := Submodule.projectionOnto_apply_of_mem_left hWC hw
    simp only [L1, LinearMap.comp_apply, h1] at h
    have : (⟨w, hw⟩ : W) = 0 := b.equivFun.injective (by simpa using h)
    simpa using congrArg Subtype.val this
  have key : ∀ v, v ∈ W ⊔ E → v ∉ E → L1 v ≠ 0 := by
    intro v hv hvE h0
    obtain ⟨w, hw, e, he, rfl⟩ := Submodule.mem_sup.mp hv
    have : L1 e = 0 := hL1C e (hEC he)
    rw [map_add, this, add_zero] at h0
    have := hL1W w hw h0
    subst this
    exact hvE (by simpa using he)
  obtain ⟨θ, hθ0, hθc, hθt⟩ := exists_adjust (W ⊔ E) L1 c t
    (fun h => key c h hc) (fun h => key t h ht)
  refine ⟨L1 + θ, fun j => ?_, fun e he => ?_, hθc, hθt⟩
  · simp [hL1x j, hθ0 (x j) (Submodule.mem_sup_left (hxW j))]
  · simp [hL1C e (hEC he), hθ0 e (Submodule.mem_sup_right he)]

end

/-- Column matrix of `x`. -/
@[expose] def colMat {N : ℕ} (x : Fin 3 → (Fin N → K)) : Matrix (Fin N) (Fin 3) K :=
  Matrix.of fun i j => x j i

theorem colMat_mulVec {N : ℕ} (x : Fin 3 → (Fin N → K)) (a : Fin 3 → K) :
    colMat x *ᵥ a = ∑ j, a j • x j := by
  ext i; simp [colMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem colMat_single {N : ℕ} (x : Fin 3 → (Fin N → K)) (j : Fin 3) :
    colMat x *ᵥ Pi.single j 1 = x j := by
  ext i
  simp [colMat, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem L_colMat {N : ℕ} (L : (Fin N → K) →ₗ[K] (Fin 3 → K)) (x : Fin 3 → (Fin N → K))
    (hLx : ∀ j, L (x j) = Pi.single j 1) (a : Fin 3 → K) : L (colMat x *ᵥ a) = a := by
  rw [colMat_mulVec, map_sum]
  ext i
  simp [hLx, Pi.single_apply, Finset.sum_apply]

theorem s2_exists_YZ (n : ℕ) (L : (Fin (3 + n) → K) →ₗ[K] (Fin 3 → K))
    (x : Fin 3 → (Fin (3 + n) → K)) (hLx : ∀ j, L (x j) = Pi.single j 1) :
    ∃ (Y : Matrix (Fin (3 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (3 + n)) K),
      LinearMap.toMatrix' L * Y = 0 ∧ Z * Y = 1 ∧ Z * colMat x = 0 ∧
      Y * Z + colMat x * LinearMap.toMatrix' L = 1 := by
  classical
  have hLX : ∀ a, L (colMat x *ᵥ a) = a := by
    intro a
    rw [colMat_mulVec, map_sum]
    ext i
    simp [hLx, Pi.single_apply, Finset.sum_apply]
  have hsurj : Function.Surjective L := fun a => ⟨colMat x *ᵥ a, hLX a⟩
  have hrank : Module.finrank K (LinearMap.ker L) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp at h
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker L) hrank
  let proj : (Fin (3 + n) → K) →ₗ[K] LinearMap.ker L :=
    LinearMap.codRestrict (LinearMap.ker L) (LinearMap.id - (colMat x).mulVecLin ∘ₗ L)
      (fun v => by simp [hLX])
  have hproj : ∀ v, (proj v : Fin (3 + n) → K) = v - colMat x *ᵥ L v := by
    intro v; rfl
  have hLm : ∀ v, LinearMap.toMatrix' L *ᵥ v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  let Y : Matrix (Fin (3 + n)) (Fin n) K := Matrix.of fun i k => (b k : Fin (3 + n) → K) i
  let Z : Matrix (Fin n) (Fin (3 + n)) K := LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ proj)
  have hY : ∀ z, Y *ᵥ z = ((b.equivFun.symm z : LinearMap.ker L) : Fin (3 + n) → K) := by
    intro z
    ext i
    simp [Y, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hZ : ∀ v, Z *ᵥ v = b.equivFun (proj v) := fun v => by
    simp only [Z]
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hprojker : ∀ u : LinearMap.ker L, proj (u : Fin (3 + n) → K) = u := by
    intro u
    apply Subtype.ext
    rw [hproj]
    have : L (u : Fin (3 + n) → K) = 0 := u.2
    simp [this]
  refine ⟨Y, Z, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.ext_iff_mulVec]
    intro z
    rw [← Matrix.mulVec_mulVec, hY, hLm]
    simpa using (b.equivFun.symm z).2
  · rw [Matrix.ext_iff_mulVec]
    intro z
    rw [← Matrix.mulVec_mulVec, hY, hZ, hprojker]
    simp only [LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
  · rw [Matrix.ext_iff_mulVec]
    intro a
    rw [← Matrix.mulVec_mulVec, hZ]
    have : proj (colMat x *ᵥ a) = 0 := by
      apply Subtype.ext
      rw [hproj, hLX]; simp
    simp [this]
  · rw [Matrix.ext_iff_mulVec]
    intro v
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZ, hLm, hY]
    simp [hproj]

end CFSG.LeanEval.Ore.GLCore
