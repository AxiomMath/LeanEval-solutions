module

public import LeanEval.Ore.Lie.GLCore.BlockPoly
public import LeanEval.Ore.Lie.GLCore.XAux
public import LeanEval.Ore.Lie.GLCore.XRank
public import LeanEval.Ore.Lie.GLCore.XCnt
public import LeanEval.Ore.Lie.GLCore.XGL
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Choice of the diagonal block `X` in the φ-peel (counting)

Setting (`Step.lean`): `B = fromBlocks X 0 (A21 * X) B'` and `E⁻¹ = fromBlocks X (-(A12 * Ei)) 0 Ei`
(`Ei = E'⁻¹`), with `B'`, `Ei` cyclic of charpoly `f' = φ * h`.  By `BlockPoly`, `B` is cyclic iff
`llBlock f' X B' (A21 * X) ≠ 0`, and `E⁻¹` is cyclic iff `urBlock f' X Ei (-(A12 * Ei)) ≠ 0`.

Proof (elementary version of the paper argument).  Let `X₀` be a companion matrix of `φ`, `X = g X₀ g⁻¹`.
* `llBlock (φ h) X B' C = h(B') * llBlock φ X B' C` (Leibniz rule, `φ(X) = 0`), and
  `llBlock φ X B' (A21 X) = llBlock φ X B' A21 * X` with `X` invertible (`φ(0) ≠ 0`).
  Hence badness of `g` means `k ↦ T k := h(B') * llBlock φ X₀ B' (A21 * k)` vanishes at `k = g`
  (`llBlock_mul_intertwine`).  `T` is linear.
* `T (w ℓᵀ)` has a left inverse `M ↦ z ᵥ* M` (`llTM_leftInverse`): pick `z` with `z · (Q^i u₀) = δ_{i,d-1}`,
  `u₀ = h(B') A21 w ≠ 0` (the vectors `Q^i u₀`, `i < d`, are independent because `φ` is irreducible and
  `φ(Q) u₀ = 0`); then the top coefficient of `φ` picks out `ℓ`.  So `ker T` has dimension `≤ d² - d`.
* The `E`-side is the same after transposing (`urBlock_eq_transpose`), with `k = (g⁻¹)ᵀ`.
* `|GL_d(q)| > 2 (q^{d²-d} - 1)` unless `(q,d) = (2,2)` (`Matrix.card_GL_field`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Counting inequality `|GL_d(K)| > 2 (q^{d²-d} - 1)` for `(q,d) ≠ (2,2)`, `d ≥ 1`. -/
theorem card_GL_gt [Fintype K] (d : ℕ) (hd : 1 ≤ d) (hqd : ¬ (Fintype.card K = 2 ∧ d = 2)) :
    2 * (Fintype.card K ^ (d * d - d) - 1) < Nat.card (GL (Fin d) K) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [Matrix.card_GL_field]
  change 2 * (Fintype.card K ^ (d * d - d) - 1) < glOrd (Fintype.card K) d
  have hpos : 0 < Fintype.card K ^ (d * d - d) := Nat.pow_pos (by omega)
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · have : d = 1 := by omega
    subst this
    simp [glOrd]
    omega
  · have := glOrd_lower (Fintype.card K) d hq h2 hqd
    omega

/-- Existence of a good diagonal block. -/
theorem exists_good_X [Finite K] {φ h : K[X]} (hφ : Irreducible φ) (hm : φ.Monic)
    (h0 : φ.coeff 0 ≠ 0)
    (hqd : ¬ (Nat.card K = 2 ∧ φ.natDegree = 2))
    (B' Ei : Matrix ι ι K) (hB' : IsCyc B' (φ * h)) (hEi : IsCyc Ei (φ * h))
    (A21 : Matrix ι (Fin φ.natDegree) K) (A12 : Matrix (Fin φ.natDegree) ι K)
    (hc : ∃ w, ∀ v, aeval B' φ *ᵥ v ≠ A21 *ᵥ w)
    (hr : ∃ (ξ : Fin φ.natDegree → K) (v : ι → K), aeval Ei φ *ᵥ v = 0 ∧ (ξ ᵥ* A12) ⬝ᵥ v ≠ 0) :
    ∃ X : Matrix (Fin φ.natDegree) (Fin φ.natDegree) K, X.charpoly = φ ∧
      llBlock (φ * h) X B' (A21 * X) ≠ 0 ∧ urBlock (φ * h) X Ei (-(A12 * Ei)) ≠ 0 := by
  classical
  haveI := Fintype.ofFinite K
  have hd : 1 ≤ φ.natDegree := natDegree_pos_iff_degree_pos.2 hφ.degree_pos
  obtain ⟨X₀, hX₀⟩ := exists_matrix_charpoly_x hm
  have hdet : IsUnit X₀.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_eq_sign_charpoly_coeff, hX₀]
    simp [h0]
  -- B-side nondegeneracy
  obtain ⟨w, hw⟩ := hc
  have hwB : aeval B' h *ᵥ (A21 *ᵥ w) ≠ 0 := by
    intro h'
    obtain ⟨v, hv⟩ := (ker_aeval_eq_range B' hB' _).1 h'
    exact hw v hv
  have hQB : aeval B' (φ * h) = 0 := by
    rw [← hB'.2]; exact minpoly.aeval K B'
  obtain ⟨zB, hzB⟩ := llTM_leftInverse hφ hm B' hQB A21 X₀ w hwB
  -- E-side nondegeneracy
  obtain ⟨ξ, v, hv0, hv1⟩ := hr
  have hEi' : IsCyc Ei (h * φ) := by rwa [mul_comm]
  obtain ⟨w1, hw1⟩ := (ker_aeval_eq_range (φ := h) (h := φ) Ei hEi' v).1 hv0
  set ψ := divX φ with hψ
  have hdec : ψ * X + C (φ.coeff 0) = φ := divX_mul_X_add φ
  set c' : K := -(φ.coeff 0)⁻¹ with hc'
  have hcc : C c' * C (φ.coeff 0) = -1 := by
    rw [← C_mul, hc']; simp [h0]
  have hpoly : C c' * (X * h * ψ) = C c' * h * φ + h := by
    linear_combination (C c' * h) * hdec - h * hcc
  have hQE : aeval Ei (φ * h) = 0 := by
    rw [← hEi.2]; exact minpoly.aeval K Ei
  have hvE : v = Ei *ᵥ (aeval Ei h *ᵥ (c' • (aeval Ei ψ *ᵥ w1))) := by
    have := congrArg (fun p => aeval Ei p *ᵥ w1) hpoly
    simp only [map_mul, map_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, aeval_X, aeval_C] at this
    have e1 : aeval Ei h *ᵥ (aeval Ei φ *ᵥ w1) = 0 := by
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hw1, hv0]
    rw [e1] at this
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, smul_zero, zero_add] at this
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, this]; exact hw1.symm
  set w2 := c' • (aeval Ei ψ *ᵥ w1) with hw2
  have hwE : aeval Eiᵀ h *ᵥ ((-(Eiᵀ * A12ᵀ)) *ᵥ ξ) ≠ 0 := by
    intro hz
    apply hv1
    have := congrArg (fun y => w2 ⬝ᵥ y) hz
    simp only [dotProduct_zero] at this
    rw [aeval_transpose'] at this
    rw [hvE]
    simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_transpose] at this ⊢
    have e : (Eiᵀ * A12ᵀ) *ᵥ ξ = ξ ᵥ* (A12 * Ei) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
        Matrix.vecMul_vecMul]
    rw [e, Matrix.neg_vecMul, Matrix.vecMul_vecMul, dotProduct_neg, neg_eq_zero,
      dotProduct_comm] at this
    simpa [Matrix.mul_assoc] using this
  have hQE' : aeval Eiᵀ (φ * h) = 0 := by rw [aeval_transpose', hQE]; simp
  obtain ⟨zE, hzE⟩ := llTM_leftInverse hφ hm Eiᵀ hQE' (-(Eiᵀ * A12ᵀ)) X₀ᵀ ξ hwE
  set TB := llTM φ (aeval B' h) B' A21 X₀ with hTB
  set TE := llTM φ (aeval Eiᵀ h) Eiᵀ (-(Eiᵀ * A12ᵀ)) X₀ᵀ with hTE
  have hiB : Function.Injective fun ℓ : Fin φ.natDegree → K => TB (vecMulVec w ℓ) :=
    Function.LeftInverse.injective (g := fun M => zB ᵥ* M) fun ℓ => hzB ℓ
  have hiE : Function.Injective fun ℓ : Fin φ.natDegree → K => TE (vecMulVec ξ ℓ) :=
    Function.LeftInverse.injective (g := fun M => zE ᵥ* M) fun ℓ => hzE ℓ
  have hne : ∀ g : GL (Fin φ.natDegree) K, g.val ≠ 0 := by
    intro g h'
    haveI : NeZero φ.natDegree := ⟨by omega⟩
    have := g.mul_inv
    rw [h', Matrix.zero_mul] at this
    exact zero_ne_one this
  have hne' : ∀ g : GL (Fin φ.natDegree) K, (g⁻¹).valᵀ ≠ 0 := by
    intro g h'
    exact hne g⁻¹ (Matrix.transpose_eq_zero.1 h')
  have hcnt := card_GL_gt (K := K) φ.natDegree hd (by
    rintro ⟨h1, h2⟩
    exact hqd ⟨by rw [Nat.card_eq_fintype_card]; exact h1, h2⟩)
  obtain ⟨g, hg1, hg2⟩ := exists_not_bad TB w hiB (fun g => g.val) Units.val_injective hne
    TE ξ hiE (fun g => (g⁻¹).valᵀ)
    (fun a b hab => inv_injective (Units.ext (Matrix.transpose_injective hab))) hne' hcnt
  set X : Matrix (Fin φ.natDegree) (Fin φ.natDegree) K := g.val * X₀ * (g⁻¹).val with hX
  have hch : X.charpoly = φ := by
    have := Matrix.charpoly_units_conj g X₀
    rw [hX, Matrix.coe_units_inv, this, hX₀]
  have hXφ : aeval X φ = 0 := by
    have := Matrix.aeval_self_charpoly X
    rwa [hch] at this
  have hinvg : (g⁻¹).val * g.val = 1 := g.inv_mul
  have hgginv : g.val * (g⁻¹).val = 1 := g.mul_inv
  have hXg : X * g.val = g.val * X₀ := by
    rw [hX, Matrix.mul_assoc, Matrix.mul_assoc, hinvg, Matrix.mul_one]
  have hXk : Xᵀ * (g⁻¹).valᵀ = (g⁻¹).valᵀ * X₀ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
    congr 1
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvg, Matrix.one_mul]
  refine ⟨X, hch, ?_, ?_⟩
  · intro h'
    apply hg1
    rw [mul_comm φ h, llBlock_mul h φ, hXφ, Matrix.mul_zero, zero_add, llBlock_mul_self] at h'
    show aeval B' h * llBlock φ X₀ B' (A21 * g.val) = 0
    rw [← llBlock_mul_intertwine φ X X₀ B' A21 g.val hXg]
    have h2 : (aeval B' h * (llBlock φ X B' A21 * g.val)) * X₀ = 0 := by
      calc (aeval B' h * (llBlock φ X B' A21 * g.val)) * X₀
          = aeval B' h * (llBlock φ X B' A21 * (g.val * X₀)) := by simp only [Matrix.mul_assoc]
        _ = (aeval B' h * (llBlock φ X B' A21 * X)) * g.val := by
          rw [← hXg]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h', Matrix.zero_mul]
    have hu : X₀ * X₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    calc aeval B' h * (llBlock φ X B' A21 * g.val)
        = ((aeval B' h * (llBlock φ X B' A21 * g.val)) * X₀) * X₀⁻¹ := by
          rw [Matrix.mul_assoc _ X₀, hu, Matrix.mul_one]
      _ = 0 := by rw [h2, Matrix.zero_mul]
  · intro h'
    apply hg2
    rw [urBlock_mul φ h, hXφ, Matrix.zero_mul, zero_add, urBlock_eq_transpose] at h'
    have h3 : aeval Eiᵀ h * llBlock φ Xᵀ Eiᵀ (-(Eiᵀ * A12ᵀ)) = 0 := by
      have := congrArg Matrix.transpose h'
      simpa [Matrix.transpose_mul, aeval_transpose'] using this
    show aeval Eiᵀ h * llBlock φ X₀ᵀ Eiᵀ (-(Eiᵀ * A12ᵀ) * (g⁻¹).valᵀ) = 0
    rw [← llBlock_mul_intertwine φ Xᵀ X₀ᵀ Eiᵀ _ _ hXk, ← Matrix.mul_assoc, h3, Matrix.zero_mul]

end CFSG.LeanEval.Ore.GLCore
