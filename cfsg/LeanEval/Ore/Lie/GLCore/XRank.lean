module

public import LeanEval.Ore.Lie.GLCore.XAux
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# GLCore: rank and dual-vector lemmas for companion-type blocks

Existence of dual vectors for an irreducible polynomial `φ` (`exists_dual_vec`), powers of polynomial evaluations (`commute_aeval_pow`), and a left-inverse statement for the lower-left block map (`llTM_leftInverse`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_dual_vec {φ : K[X]} (hφ : Irreducible φ) (Q : Matrix ι ι K) (u0 : ι → K)
    (hu0 : u0 ≠ 0) (hφu : aeval Q φ *ᵥ u0 = 0) :
    ∃ z : ι → K, (∀ i, i + 1 < φ.natDegree → z ⬝ᵥ (Q ^ i *ᵥ u0) = 0) ∧
      z ⬝ᵥ (Q ^ (φ.natDegree - 1) *ᵥ u0) = 1 := by
  set d := φ.natDegree with hd
  set p : Submodule K (ι → K) := Submodule.span K (Set.range fun i : Fin (d - 1) => Q ^ (i : ℕ) *ᵥ u0)
  have hnot : Q ^ (d - 1) *ᵥ u0 ∉ p := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    set r : K[X] := ∑ i : Fin (d - 1), C (c i) * X ^ (i : ℕ) with hr_def
    have hr : r.degree < ((d - 1 : ℕ) : WithBot ℕ) := degree_sum_fin_lt c
    set pp : K[X] := X ^ (d - 1) - r with hpp
    have hpm : pp.Monic := monic_X_pow_sub hr
    have hpdeg : pp.natDegree = d - 1 := by
      apply natDegree_eq_of_degree_eq_some
      rw [hpp, degree_sub_eq_left_of_degree_lt (by simpa using hr)]
      simp
    have hpu : aeval Q pp *ᵥ u0 = 0 := by
      simp only [hpp, hr_def, map_sub, map_sum, map_mul, aeval_X_pow, aeval_C, map_pow, aeval_X,
        Matrix.sub_mulVec, Matrix.sum_mulVec]
      rw [← hc, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Algebra.smul_def, Matrix.smul_mulVec]
    by_cases hdvd : φ ∣ pp
    · have := natDegree_le_of_dvd hdvd hpm.ne_zero
      have hdpos : 0 < d := natDegree_pos_iff_degree_pos.2 hφ.degree_pos
      omega
    · obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hφ).2 hdvd
      apply hu0
      have := congrArg (fun p => aeval Q p *ᵥ u0) hab
      simp only [map_add, map_mul, map_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hφu, hpu,
        Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at this
      exact this.symm
  obtain ⟨f, hfx, hpf⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hf : ∀ y, f y = (fun r => f (fun j => if r = j then 1 else 0)) ⬝ᵥ y := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp [dotProduct, mul_comm]
  refine ⟨(f (Q ^ (d - 1) *ᵥ u0))⁻¹ • (fun r => f (fun j => if r = j then 1 else 0)), ?_, ?_⟩
  · intro i hi
    rw [smul_dotProduct, ← hf]
    have : Q ^ i *ᵥ u0 ∈ p := Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
    simp [LinearMap.mem_ker.1 (hpf this)]
  · rw [smul_dotProduct, ← hf]
    simp [inv_mul_cancel₀ hfx]

theorem commute_aeval_pow (Q : Matrix ι ι K) (h : K[X]) (i : ℕ) :
    aeval Q h * Q ^ i = Q ^ i * aeval Q h := by
  have := congrArg (aeval Q) (mul_comm h (X ^ i))
  simpa using this

theorem llTM_leftInverse {φ h : K[X]} (hφ : Irreducible φ) (hm : φ.Monic) (Q : Matrix ι ι K)
    (hQ : aeval Q (φ * h) = 0) (D : Matrix ι (Fin φ.natDegree) K)
    (P₀ : Matrix (Fin φ.natDegree) (Fin φ.natDegree) K) (w : Fin φ.natDegree → K)
    (hw : aeval Q h *ᵥ (D *ᵥ w) ≠ 0) :
    ∃ z : ι → K, ∀ ℓ, z ᵥ* (llTM φ (aeval Q h) Q D P₀ (vecMulVec w ℓ)) = ℓ := by
  set u0 := aeval Q h *ᵥ (D *ᵥ w) with hu0
  have hφu : aeval Q φ *ᵥ u0 = 0 := by
    rw [hu0, Matrix.mulVec_mulVec, ← map_mul, hQ, Matrix.zero_mulVec]
  obtain ⟨z, hz0, hz1⟩ := exists_dual_vec hφ Q u0 hw hφu
  refine ⟨z, fun ℓ => ?_⟩
  have term : ∀ i m : ℕ, z ᵥ* (aeval Q h * (Q ^ i * (D * vecMulVec w ℓ) * P₀ ^ m)) =
      (z ⬝ᵥ (Q ^ i *ᵥ u0)) • (ℓ ᵥ* P₀ ^ m) := by
    intro i m
    simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_vecMulVec]
    have e : aeval Q h *ᵥ (Q ^ i *ᵥ (D *ᵥ w)) = Q ^ i *ᵥ u0 := by
      rw [hu0]
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, commute_aeval_pow]
    rw [e]
  have hcoef : φ.coeff φ.natDegree = 1 := hm
  unfold llTM
  simp only [LinearMap.coe_mk, AddHom.coe_mk, llBlock, Matrix.mul_sum, Matrix.mul_smul]
  rw [Matrix.vecMul_sum]
  simp only [Matrix.vecMul_smul, Matrix.vecMul_sum, term]
  rw [Finset.sum_range_succ]
  have h1 : ∀ j ∈ Finset.range φ.natDegree,
      φ.coeff j • ∑ a ∈ Finset.range j, (z ⬝ᵥ (Q ^ a *ᵥ u0)) • (ℓ ᵥ* P₀ ^ (j - 1 - a)) = 0 := by
    intro j hj
    rw [Finset.sum_eq_zero, smul_zero]
    intro a ha
    rw [hz0 a (by have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hj; omega), zero_smul]
  rw [Finset.sum_eq_zero h1, zero_add, hcoef, one_smul,
    Finset.sum_eq_single (φ.natDegree - 1)]
  · have : φ.natDegree - 1 - (φ.natDegree - 1) = 0 := by omega
    simp [hz1, this]
  · intro a ha hne
    rw [hz0 a (by have := Finset.mem_range.1 ha; omega), zero_smul]
  · intro hn
    exfalso; apply hn
    rw [Finset.mem_range]
    have : 0 < φ.natDegree := natDegree_pos_iff_degree_pos.2 hφ.degree_pos
    omega

end CFSG.LeanEval.Ore.GLCore
