module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complement data `Y`, `Z` for a left-invertible `Xm` (matrix level)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem exists_YZ (d n : ℕ) (Xm : Matrix (Fin (d + n)) (Fin d) K)
    (Lm : Matrix (Fin d) (Fin (d + n)) K) (h1 : Lm * Xm = 1) :
    ∃ (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K),
      Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧ Y * Z + Xm * Lm = 1 := by
  set f : (Fin d → K) →ₗ[K] (Fin (d + n) → K) := Matrix.toLin' Xm with hf
  set g : (Fin (d + n) → K) →ₗ[K] (Fin d → K) := Matrix.toLin' Lm with hg
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [hf, hg, ← Matrix.toLin'_mul, h1, Matrix.toLin'_one]
  set π : (Fin (d + n) → K) →ₗ[K] (Fin (d + n) → K) := LinearMap.id - f ∘ₗ g with hπ
  have hgπ : ∀ v, g (π v) = 0 := by
    intro v
    have := LinearMap.congr_fun hgf (g v)
    simp only [hπ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub] at this ⊢
    simp [this]
  have hπf : ∀ w, π (f w) = 0 := by
    intro w
    have := LinearMap.congr_fun hgf w
    simp only [hπ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at this ⊢
    simp [this]
  set U : Submodule K (Fin (d + n) → K) := LinearMap.ker g with hU
  have hrange : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w; exact ⟨f w, by simpa using LinearMap.congr_fun hgf w⟩
  have hfr : Module.finrank K U = n := by
    have := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, finrank_top] at this
    simp at this
    omega
  let b : Module.Basis (Fin n) K U := Module.finBasisOfFinrankEq K U hfr
  let Ylin : (Fin n → K) →ₗ[K] (Fin (d + n) → K) := U.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let Zlin : (Fin (d + n) → K) →ₗ[K] (Fin n → K) :=
    b.equivFun.toLinearMap ∘ₗ π.codRestrict U (fun v => by simpa [hU] using hgπ v)
  have hYapp : ∀ w, Ylin w = ((b.equivFun.symm w : U) : Fin (d + n) → K) := fun w => rfl
  have hZapp : ∀ v, Zlin v = b.equivFun ⟨π v, by simpa [hU] using hgπ v⟩ := fun v => rfl
  have hY : ∀ w, Ylin w ∈ U := fun w => by rw [hYapp]; exact (b.equivFun.symm w).2
  have hπY : ∀ y ∈ U, π y = y := by
    intro y hy
    have : g y = 0 := hy
    simp [hπ, this]
  have hgY : ∀ w, g (Ylin w) = 0 := fun w => LinearMap.mem_ker.mp (hY w)
  have hZY : ∀ w, Zlin (Ylin w) = w := by
    intro w
    rw [hZapp]
    have e : (⟨π (Ylin w), by simpa [hU] using hgπ _⟩ : U) = b.equivFun.symm w :=
      Subtype.ext ((hπY _ (hY w)).trans (hYapp w))
    rw [e]; exact b.equivFun.apply_symm_apply w
  have hZf : ∀ w, Zlin (f w) = 0 := by
    intro w
    rw [hZapp]
    have e : (⟨π (f w), by simpa [hU] using hgπ _⟩ : U) = 0 := Subtype.ext (hπf w)
    rw [e]; exact map_zero _
  have hYZ : ∀ v, Ylin (Zlin v) + f (g v) = v := by
    intro v
    rw [hYapp, hZapp, b.equivFun.symm_apply_apply]
    simp [hπ]
  have hLm : LinearMap.toMatrix' g = Lm := LinearMap.toMatrix'_toLin' Lm
  have hXm : LinearMap.toMatrix' f = Xm := LinearMap.toMatrix'_toLin' Xm
  refine ⟨LinearMap.toMatrix' Ylin, LinearMap.toMatrix' Zlin, ?_, ?_, ?_, ?_⟩
  · rw [← hLm, ← LinearMap.toMatrix'_comp]
    have : g ∘ₗ Ylin = 0 := LinearMap.ext fun w => by simpa using hgY w
    rw [this]; simp
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun w => by simpa using hZY w
  · rw [← hXm, ← LinearMap.toMatrix'_comp]
    have : Zlin ∘ₗ f = 0 := LinearMap.ext fun w => by simpa using hZf w
    rw [this]; simp
  · rw [← hXm, ← hLm, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add,
      ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun v => by simpa using hYZ v

end CFSG.LeanEval.Ore.GLCore
