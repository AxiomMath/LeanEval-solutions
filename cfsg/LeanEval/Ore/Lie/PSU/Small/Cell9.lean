module

public import LeanEval.Ore.Lie.PSU.Small.Cell8
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Odd cell lemma: choosing `v` (S-P1, odd `n`)

If `B^† J D + D^† J B + e^† e = 0` (isotropy of the column block `(B; e; D)`) then `ker B ≤ ker e`,
hence `e = -v B` for some row `v`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dot_adj {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b K) (x : b → K) (y : a → K) :
    dotProduct (σ ∘ x) ((adjM σ M).mulVec y) = dotProduct (σ ∘ (M.mulVec x)) y := by
  simp only [dotProduct, mulVec, adjM, Function.comp, Matrix.transpose_apply, Matrix.map_apply,
    Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ker_le (J B D : Matrix ι ι K) (e : Matrix (Fin 1) ι K)
    (hiso : adjM σ e * e + adjM σ B * (J * D) + adjM σ D * (adjM σ J * B) = 0)
    (x : ι → K) (hx : B.mulVec x = 0) : e.mulVec x = 0 := by
  have h := congrArg (fun M : Matrix ι ι K => dotProduct (σ ∘ x) (M.mulVec x)) hiso
  simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec,
    dotProduct_zero, dot_adj, hx, Matrix.mulVec_zero] at h
  simp only [Function.comp, Pi.zero_apply, map_zero, zero_dotProduct, add_zero] at h
  have h0 : σ (e.mulVec x 0) * e.mulVec x 0 = 0 := by simpa [dotProduct, Function.comp] using h
  have : e.mulVec x 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact (map_eq_zero σ).1 h1
    · exact h1
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst this; exact this

theorem exists_v (B : Matrix ι ι K) (e : Matrix (Fin 1) ι K)
    (h : ∀ x : ι → K, B.mulVec x = 0 → e.mulVec x = 0) :
    ∃ v : Matrix (Fin 1) ι K, e = -(v * B) := by
  let L : ι → (ι → K) →ₗ[K] K := fun i => LinearMap.proj i ∘ₗ B.mulVecLin
  let F : (ι → K) →ₗ[K] K := LinearMap.proj 0 ∘ₗ e.mulVecLin
  have hle : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker F := by
    intro x hx
    have hB : B.mulVec x = 0 := by
      funext i
      have := (Submodule.mem_iInf _).1 hx i
      simpa [L] using this
    simp [F, h x hB]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hle)
  refine ⟨Matrix.of fun _ i => -c i, ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have := congrArg (fun f : (ι → K) →ₗ[K] K => f (Pi.single j 1)) hc
  simp [L, F, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] at this ⊢
  exact this.symm

end CFSG.LeanEval.Ore.SUn.Cell
