module

public import LeanEval.Ore.Lie.PSL.SmallField.RegLower
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

/-- the functional `x ↦ b ⬝ᵥ x` -/
def dotFun {n : ℕ} (b : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  ∑ i, b i • LinearMap.proj i

theorem dotFun_apply {n : ℕ} (b x : Fin n → K) : dotFun b x = b ⬝ᵥ x := by
  simp [dotFun, dotProduct]

/-- A linearly independent family ending in a prescribed nonzero vector. -/
theorem exists_indep_ending {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (a : W) (ha : a ≠ 0) :
    ∀ m : ℕ, m + 1 ≤ finrank K W → ∃ f : Fin (m + 1) → W, LinearIndependent K f ∧ f (Fin.last m) = a := by
  intro m
  induction m with
  | zero =>
    intro _
    haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    refine ⟨fun _ => a, ?_, rfl⟩
    exact linearIndependent_unique_iff.2 (show a ≠ 0 from ha)
  | succ m ih =>
    intro hm
    obtain ⟨f, hf, hl⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hf (by omega)
    refine ⟨Fin.cons y f, hy, ?_⟩
    have : (Fin.last (m + 1)) = (Fin.last m).succ := rfl
    rw [this, Fin.cons_succ, hl]

theorem exists_adapted (k : ℕ) (a b : Fin (k + 2) → K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ⬝ᵥ a = 0) :
    ∃ Ti Tm : Matrix (Fin (k + 2)) (Fin (k + 2)) K, Ti * Tm = 1 ∧ Tm * Ti = 1 ∧
      Ti *ᵥ (Pi.single (Fin.last (k + 1)) 1) = a ∧ b ᵥ* Ti = Pi.single 0 1 := by
  set φ : (Fin (k + 2) → K) →ₗ[K] K := dotFun b with hφ
  -- a vector with φ v0 = 1
  obtain ⟨x, hx⟩ : ∃ x, b ⬝ᵥ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hb
    funext i
    have := h (Pi.single i 1)
    simpa using this
  set v0 : Fin (k + 2) → K := (b ⬝ᵥ x)⁻¹ • x with hv0
  have hv0φ : φ v0 = 1 := by
    rw [hφ, dotFun_apply, hv0, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  have hsurj : Function.Surjective φ := fun y => ⟨y • v0, by rw [map_smul, hv0φ, smul_eq_mul, mul_one]⟩
  have hrank : finrank K (LinearMap.ker φ) = k + 1 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self, Module.finrank_fin_fun] at this
    omega
  have haW : a ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ, dotFun_apply]; exact hba
  obtain ⟨f, hf, hlast⟩ := exists_indep_ending (K := K) (W := LinearMap.ker φ) ⟨a, haW⟩
    (by simpa using ha) k (by rw [hrank])
  let bW : Basis (Fin (k + 1)) K (LinearMap.ker φ) :=
    basisOfLinearIndependentOfCardEqFinrank hf (by rw [hrank]; simp)
  have hbW : ∀ i, bW i = f i := fun i => by simp [bW]
  let B : Basis (Fin (k + 2)) K (Fin (k + 2) → K) :=
    Basis.mkFinCons v0 bW
      (fun c y hy h => by
        have := congrArg φ h
        rw [map_add, map_smul, hv0φ, smul_eq_mul, mul_one, (LinearMap.mem_ker.1 hy), add_zero,
          map_zero] at this
        exact this)
      (fun z => ⟨- φ z, by
        rw [LinearMap.mem_ker, map_add, map_smul, hv0φ, smul_eq_mul, mul_one]; simp⟩)
  have hB0 : B 0 = v0 := by simp [B]
  have hBs : ∀ i, B i.succ = (bW i : Fin (k + 2) → K) := fun i => by simp [B]
  let e := Pi.basisFun K (Fin (k + 2))
  refine ⟨e.toMatrix B, B.toMatrix e, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_, ?_⟩
  · funext i
    have hl : B (Fin.last (k + 1)) = a := by
      have : Fin.last (k + 1) = (Fin.last k).succ := rfl
      rw [this, hBs, hbW, hlast]
    have := congrFun (mulVec_single_one (e.toMatrix B) (Fin.last (k + 1))) i
    rw [this]
    simp [Basis.toMatrix_apply, e, hl]
  · funext j
    have hj : (b ᵥ* e.toMatrix B) j = φ (B j) := by
      rw [hφ, dotFun_apply]
      simp [vecMul, dotProduct, Basis.toMatrix_apply, e]
    rw [hj]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hB0, hv0φ]; simp
    · rw [hBs]
      have := LinearMap.mem_ker.1 (bW i).2
      rw [this]; simp

end CFSG.LeanEval.Ore.F2
