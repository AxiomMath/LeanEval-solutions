module

public import LeanEval.Ore.Lie.PSp.Gauss.Step
public import LeanEval.Ore.Lie.PSp.Gauss.LUAux
public import LeanEval.Ore.Lie.PSp.Torus

/-!
# From the abstract Gauss decomposition to symplectic matrices

* `isSp_of_LU`: the unitriangular factors of a symplectic matrix are symplectic
  (paper proof: with `τ A = J⁻¹ A⁻ᵀ J` we have `τ M = M`, `τ` swaps lower/upper unitriangular, so
  `L⁻¹ τ(L) = U τ(U)⁻¹` is both lower and upper unitriangular, hence `1`).
* `gauss_matrix`: apply `exists_gauss` to `K^{2n}` with the form `x ⬝ J y`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open PSpTorus Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem isSp_of_LU {M L U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSp M)
    (hL : IsLoUni L) (hU : IsUpUni U) (h : M = L * U) : IsSp L ∧ IsSp U := by
  have h1 : st U * (st L * L) * U = 1 := by
    have := (isSp_iff_st M).1 hM
    rw [h, st_mul] at this
    simpa only [Matrix.mul_assoc] using this
  obtain ⟨B, hB, hB1, hB2⟩ := upuni_inv (isUpUni_st hU)
  obtain ⟨C, hC, hC1, hC2⟩ := upuni_inv hU
  have hX : st L * L = B * C := by
    calc st L * L = (B * st U) * (st L * L) * (U * C) := by rw [hB2, hC1]; simp
      _ = B * (st U * (st L * L) * U) * C := by simp only [Matrix.mul_assoc]
      _ = B * C := by rw [h1]; simp
  have hX1 : st L * L = 1 :=
    lo_up_eq_one ((isLoUni_st hL).mul hL) (by rw [hX]; exact hB.mul hC)
  refine ⟨(isSp_iff_st L).2 hX1, (isSp_iff_st U).2 ?_⟩
  rwa [hX1, Matrix.mul_one] at h1

lemma Jm_transpose : (Jm n K)ᵀ = -Jm n K := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Jm, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

theorem gauss_matrix (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hg : IsSp g)
    (hne : g ≠ -1) :
    ∃ k L U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K, IsSp k ∧ IsSp L ∧ IsSp U ∧
      IsLoUni L ∧ IsUpUni U ∧ g * k = k * (L * U) := by
  classical
  let ω : LinearMap.BilinForm K (Fin n ⊕ Fin n → K) := Matrix.toBilin' (Jm n K)
  have hω : ∀ x y, ω x y = x ⬝ᵥ (Jm n K) *ᵥ y := fun x y => Matrix.toBilin'_apply' _ x y
  have hdot : ∀ (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) x y,
      (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
    intro A x y
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
    rw [dotProduct_comm]
  have halt : ω.IsAlt := by
    intro x
    rw [hω]
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Jm, Matrix.fromBlocks,
      Matrix.one_apply, mul_comm]
  have hsep : ω.SeparatingLeft := by
    intro x hx
    have h1 : (Jm n K)ᵀ *ᵥ x = 0 := by
      ext j
      have e := hdot (Jm n K)ᵀ x (Pi.single j 1)
      rw [Matrix.transpose_transpose, ← hω, hx] at e
      simpa using e
    rw [Jm_transpose, Matrix.neg_mulVec, neg_eq_zero] at h1
    have h2 := congrArg (fun v => Jm n K *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, Jm_mul_Jm, Matrix.mulVec_zero, Matrix.neg_mulVec,
      Matrix.one_mulVec, neg_eq_zero] at h2
    exact h2
  have hfin : Module.finrank K (Fin n ⊕ Fin n → K) = 2 * n := by simp [two_mul]
  let h : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K) := Matrix.mulVecLin g
  have hiso : ∀ x y, ω (h x) (h y) = ω x y := by
    intro x y
    simp only [h, Matrix.mulVecLin_apply, hω]
    have hg' : gᵀ * Jm n K * g = Jm n K := hg
    rw [hdot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg']
  have hne' : ∃ x, h x ≠ -x := by
    by_contra hc
    push Not at hc
    apply hne
    ext i j
    have := congrFun (hc (Pi.single j 1)) i
    simpa [h, Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  obtain ⟨b, L, U, hb, hL, hU, hLU⟩ := exists_gauss n ω halt hsep hfin h hiso (Or.inr hne')
  let k : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.of fun i j => b j i
  have hkJ : ∀ i j, (kᵀ * Jm n K * k) i j = ω (b i) (b j) := by
    intro i j
    rw [hω]
    simp only [k, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hk : IsSp k := by
    ext i j
    rw [hkJ]
    rcases i with i | i <;> rcases j with j | j
    · simp [Jm, hb.inl_inl]
    · simp [Jm, hb.inl_inr, Matrix.one_apply]
    · simp [Jm, hb.inr_inl halt, Matrix.one_apply, eq_comm]
      split_ifs <;> simp
    · simp [Jm, hb.inr_inr]
  let Lm := LinearMap.toMatrix b b (L : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K))
  let Um := LinearMap.toMatrix b b (U : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K))
  have hLm : IsLoUni Lm := (isLoUni_toMatrix_iff b _).2 hL
  have hUm : IsUpUni Um := (isUpUni_toMatrix_iff b _).2 hU
  have hh : h = (L : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K)) ∘ₗ
      (U : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K)) := by
    exact LinearMap.ext fun z => hLU z
  have hMm : LinearMap.toMatrix b b h = Lm * Um := by
    rw [hh, LinearMap.toMatrix_comp b b b]
  have hgk0 : g * k = k * LinearMap.toMatrix b b h := by
    ext r j
    have := congrFun (b.sum_repr (h (b j))) r
    rw [Finset.sum_apply] at this
    calc (g * k) r j = h (b j) r := by
          simp [h, Matrix.mul_apply, Matrix.mulVec, dotProduct, k]
      _ = _ := by
          rw [← this]
          simp [Matrix.mul_apply, k, LinearMap.toMatrix_apply, mul_comm]
  have hgk : g * k = k * (Lm * Um) := by rw [← hMm]; exact hgk0
  have hMsp : IsSp (Lm * Um) := by
    have hg' : gᵀ * Jm n K * g = Jm n K := hg
    have hk' : kᵀ * Jm n K * k = Jm n K := hk
    show (Lm * Um)ᵀ * Jm n K * (Lm * Um) = Jm n K
    calc (Lm * Um)ᵀ * Jm n K * (Lm * Um) = (Lm * Um)ᵀ * (kᵀ * Jm n K * k) * (Lm * Um) := by
          rw [hk']
      _ = (k * (Lm * Um))ᵀ * Jm n K * (k * (Lm * Um)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = kᵀ * (gᵀ * Jm n K * g) * k := by
          rw [← hgk]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jm n K := by rw [hg', hk']
  obtain ⟨hLs, hUs⟩ := isSp_of_LU hMsp hLm hUm rfl
  exact ⟨k, Lm, Um, hk, hLs, hUs, hLm, hUm, hgk⟩

end CFSG.LeanEval.Ore.PSpGauss
