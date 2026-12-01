module

public import LeanEval.Ore.Lie.PSL.CyclicFactor
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Cyclicity of block triangular matrices with coprime cyclic diagonal blocks
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- cyclic vector, for a matrix over an arbitrary finite index type. -/
@[expose] def IsCycVec (M : Matrix ι ι K) (v : ι → K) : Prop := ∀ x, ∃ p : K[X], aeval M p *ᵥ v = x

theorem aeval_fromBlocks_lower (A : Matrix ι ι K) (B : Matrix κ κ K) (C : Matrix κ ι K) (p : K[X]) :
    ∃ E : Matrix κ ι K,
      aeval (fromBlocks A 0 C B) p = fromBlocks (aeval A p) 0 E (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨E1, h1⟩ := hp
    obtain ⟨E2, h2⟩ := hq
    refine ⟨E1 + E2, ?_⟩
    rw [map_add, map_add, map_add, h1, h2, fromBlocks_add]
    simp
  | monomial k a =>
    have hpow : ∀ k : ℕ, ∃ E : Matrix κ ι K, (fromBlocks A 0 C B) ^ k = fromBlocks (A ^ k) 0 E (B ^ k) := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp [fromBlocks_one]⟩
      | succ k ih =>
        obtain ⟨E, hE⟩ := ih
        refine ⟨E * A + B ^ k * C, ?_⟩
        rw [pow_succ, hE, fromBlocks_multiply]
        simp [pow_succ]
    obtain ⟨E, hE⟩ := hpow k
    refine ⟨a • E, ?_⟩
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hE]
    rw [fromBlocks_smul, smul_zero]

theorem isUnit_aeval_of_coprime' (B : Matrix κ κ K) (f : K[X]) (hcop : IsCoprime f B.charpoly) :
    IsUnit (aeval B f) := by
  obtain ⟨u, v, h⟩ := hcop
  have h1 := congrArg (aeval B) h
  rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, map_one] at h1
  have hd : (aeval B u).det * (aeval B f).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).2 ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hd), rfl⟩

theorem isCycVec_fromBlocks_lower (A : Matrix ι ι K) (B : Matrix κ κ K) (C : Matrix κ ι K)
    (hA : ∃ a, IsCycVec A a) (hB : ∃ w, IsCycVec B w) (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ v, IsCycVec (fromBlocks A 0 C B) v := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨w, hw⟩ := hB
  set M := fromBlocks A 0 C B with hM
  obtain ⟨Eχ, hEχ⟩ := aeval_fromBlocks_lower A B C A.charpoly
  rw [Matrix.aeval_self_charpoly] at hEχ
  have hF : IsUnit (aeval B A.charpoly) := isUnit_aeval_of_coprime' B _ hcop
  set F := aeval B A.charpoly with hFdef
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).1 hF
  set b : κ → K := F⁻¹ *ᵥ (w - Eχ *ᵥ a) with hb
  have hFb : F *ᵥ b = w - Eχ *ᵥ a := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hFdet, Matrix.one_mulVec]
  refine ⟨Sum.elim a b, fun x => ?_⟩
  obtain ⟨p, hp⟩ := ha (x ∘ Sum.inl)
  obtain ⟨Ep, hEp⟩ := aeval_fromBlocks_lower A B C p
  set y : κ → K := Ep *ᵥ a + aeval B p *ᵥ b with hy
  obtain ⟨r, hr⟩ := hw ((x ∘ Sum.inr) - y)
  obtain ⟨Er, hEr⟩ := aeval_fromBlocks_lower A B C r
  refine ⟨p + r * A.charpoly, ?_⟩
  have h1 : aeval M p *ᵥ Sum.elim a b = Sum.elim (x ∘ Sum.inl) y := by
    rw [hM, hEp, fromBlocks_mulVec]
    simp [hp, hy]
  have h2 : aeval M A.charpoly *ᵥ Sum.elim a b = Sum.elim (0 : ι → K) w := by
    rw [hM, hEχ, fromBlocks_mulVec]
    simp [hFb]
  have h3 : aeval M r *ᵥ (Sum.elim (0 : ι → K) w : ι ⊕ κ → K) = Sum.elim (0 : ι → K) ((x ∘ Sum.inr) - y) := by
    rw [hM, hEr, fromBlocks_mulVec]
    simp [hr]
  rw [map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h2, h3, h1]
  funext i
  rcases i with i | j
  · simp
  · simp

theorem aeval_submatrix_equiv' {ι' : Type} [Fintype ι'] [DecidableEq ι'] (σ : ι ≃ ι') (M : Matrix ι' ι' K)
    (p : K[X]) : aeval (M.submatrix σ σ) p = (aeval M p).submatrix σ σ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]; rfl
  | monomial k a =>
    have hpow : ∀ k : ℕ, (M.submatrix σ σ) ^ k = (M ^ k).submatrix σ σ := by
      intro k
      induction k with
      | zero => simp [Matrix.submatrix_one_equiv]
      | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, Matrix.smul_mul, Matrix.one_mul]
    rfl

theorem isCycVec_submatrix {ι' : Type} [Fintype ι'] [DecidableEq ι'] (σ : ι ≃ ι') {M : Matrix ι' ι' K}
    {v : ι' → K} (h : IsCycVec M v) : IsCycVec (M.submatrix σ σ) (v ∘ σ) := by
  intro x
  obtain ⟨p, hp⟩ := h (x ∘ σ.symm)
  refine ⟨p, ?_⟩
  rw [aeval_submatrix_equiv']
  funext i
  have := congrFun hp (σ i)
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Fintype.sum_equiv σ (fun j => (aeval M p) (σ i) (σ j) * v (σ j)) (fun j' => (aeval M p) (σ i) j' * v j')
      (fun j => rfl)] using this

theorem isCycVec_fromBlocks_upper (A : Matrix ι ι K) (B : Matrix κ κ K) (E : Matrix ι κ K)
    (hA : ∃ a, IsCycVec A a) (hB : ∃ w, IsCycVec B w) (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ v, IsCycVec (fromBlocks A E 0 B) v := by
  obtain ⟨v, hv⟩ := isCycVec_fromBlocks_lower B A E hB hA hcop.symm
  refine ⟨v ∘ Sum.swap, ?_⟩
  have := isCycVec_submatrix (Equiv.sumComm ι κ) hv
  have e : (fromBlocks B 0 E A).submatrix (Equiv.sumComm ι κ) (Equiv.sumComm ι κ) = fromBlocks A E 0 B := by
    simpa using fromBlocks_submatrix_sum_swap_sum_swap B 0 E A
  rw [e] at this
  exact this

end CFSG.LeanEval.Ore