module

public import LeanEval.Ore.Lie.GLCore.Bridge
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A cyclic matrix is symmetrically similar to its transpose

`exists_symm_conj_transpose`: if `B` is cyclic (`IsCyc B f`) then there is a symmetric invertible `S`
with `Bᵀ = S B S⁻¹`.  Construction: `x` a cyclic vector, `bⱼ = Bʲ x` a basis, `φ` the last coordinate
functional, and the symmetric `B`-self-adjoint form `β(u,v) = φ(p_u(B) v)` (`p_u(B) x = u`); its Gram
matrix in the basis is the Hankel matrix `H_{ij} = φ(B^{i+j} x)`, which is anti-triangular with `1`s on the
antidiagonal, hence invertible.

`siegelRegular_transpose`: for cyclic `s`, `SiegelRegular s ⇒ SiegelRegular sᵀ`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem cyc_basis' {n : ℕ} [NeZero n] {s : Matrix (Fin n) (Fin n) K} {f : K[X]} (hs : IsCyc s f) :
    ∃ (x : Fin n → K) (B : Module.Basis (Fin n) K (Fin n → K)), ∀ j, B j = s ^ (j : ℕ) *ᵥ x := by
  obtain ⟨x, hx1, hx2⟩ := hs.exists_vec
  have hdeg := hs.natDegree_eq
  rw [Fintype.card_fin] at hdeg
  have hli : LinearIndependent K (fun j : Fin n => s ^ (j : ℕ) *ᵥ x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    set q : K[X] := ∑ i : Fin n, C (c i) * X ^ (i : ℕ) with hq
    have h1 : aeval s q *ᵥ x = 0 := by
      rw [← hc]
      simp only [hq, map_sum, map_mul, aeval_C, aeval_X_pow, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have h2 := hx1 q h1
    have h3 : q = 0 := by
      refine eq_zero_of_dvd_of_degree_lt h2 ?_
      have : q.degree < (n : WithBot ℕ) := degree_sum_fin_lt c
      rw [degree_eq_natDegree hs.monic.ne_zero, hdeg]
      exact_mod_cast this
    have := congrArg (fun p => p.coeff j) h3
    simp only [hq, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij
      have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [this]
    · simp
  refine ⟨x, basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun j => ?_⟩
  simp

section Core

variable {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
  (Bs : Module.Basis (Fin n) K (Fin n → K))

/-- last index -/
def lastIdx (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩

/-- the last-coordinate functional -/
noncomputable def phiL : (Fin n → K) →ₗ[K] K := Bs.coord (lastIdx n)

/-- the moment sequence `φ(B^m x)` -/
noncomputable def hseq (m : ℕ) : K := phiL Bs (B ^ m *ᵥ x)

/-- Hankel matrix -/
noncomputable def Hmat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => hseq B x Bs ((i : ℕ) + j)

/-- coordinate matrix: `Q v = Bs.repr v` -/
noncomputable def Qmat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => Bs.repr (Pi.single j 1) i

theorem Qmat_mulVec (v : Fin n → K) : Qmat Bs *ᵥ v = fun i => Bs.repr v i := by
  ext i
  simp only [Qmat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h : v = ∑ j, v j • (Pi.single j 1 : Fin n → K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  simp [map_sum, mul_comm]

theorem Hmat_mulVec_Q (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (i : Fin n) (v : Fin n → K) :
    (Hmat B x Bs *ᵥ (Qmat Bs *ᵥ v)) i = phiL Bs (B ^ (i : ℕ) *ᵥ v) := by
  rw [Qmat_mulVec]
  simp only [Hmat, Matrix.mulVec, dotProduct, Matrix.of_apply, hseq]
  have h : v = ∑ j, Bs.repr v j • Bs j := (Bs.sum_repr v).symm
  conv_rhs => rw [h]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hBs j, Matrix.mulVec_mulVec, ← pow_add, mul_comm]

/-- the polynomial `p_u` with `p_u(B) x = u` -/
noncomputable def pOf (u : Fin n → K) : K[X] := ∑ i : Fin n, C (Bs.repr u i) * X ^ (i : ℕ)

theorem aeval_pOf_mulVec (u v : Fin n → K) :
    aeval B (pOf Bs u) *ᵥ v = ∑ i : Fin n, Bs.repr u i • (B ^ (i : ℕ) *ᵥ v) := by
  simp only [pOf, map_sum, map_mul, aeval_C, aeval_X_pow, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]

theorem aeval_pOf_x (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (u : Fin n → K) :
    aeval B (pOf Bs u) *ᵥ x = u := by
  rw [aeval_pOf_mulVec]
  conv_rhs => rw [← Bs.sum_repr u]
  exact Finset.sum_congr rfl fun i _ => by rw [hBs i]

/-- the bilinear form with Gram matrix `H` in the Krylov basis -/
noncomputable def betaF (u v : Fin n → K) : K :=
  (Qmat Bs *ᵥ u) ⬝ᵥ (Hmat B x Bs *ᵥ (Qmat Bs *ᵥ v))

theorem betaF_eq (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (u v : Fin n → K) :
    betaF B x Bs u v = phiL Bs (aeval B (pOf Bs u) *ᵥ v) := by
  rw [betaF, Qmat_mulVec, aeval_pOf_mulVec, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Hmat_mulVec_Q B x Bs hBs]

theorem betaF_poly (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (u v : Fin n → K) :
    betaF B x Bs u v = phiL Bs (aeval B (pOf Bs u * pOf Bs v) *ᵥ x) := by
  rw [betaF_eq B x Bs hBs, map_mul, ← Matrix.mulVec_mulVec, aeval_pOf_x B x Bs hBs]

theorem betaF_B (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (u v : Fin n → K) :
    betaF B x Bs (B *ᵥ u) v = betaF B x Bs u (B *ᵥ v) := by
  have hBu : aeval B (pOf Bs (B *ᵥ u)) *ᵥ x = aeval B (X * pOf Bs u) *ᵥ x := by
    rw [aeval_pOf_x B x Bs hBs, map_mul, aeval_X, ← Matrix.mulVec_mulVec, aeval_pOf_x B x Bs hBs]
  have hBv : aeval B (pOf Bs (B *ᵥ v)) *ᵥ x = aeval B (X * pOf Bs v) *ᵥ x := by
    rw [aeval_pOf_x B x Bs hBs, map_mul, aeval_X, ← Matrix.mulVec_mulVec, aeval_pOf_x B x Bs hBs]
  have key : ∀ p p' q : K[X], aeval B p *ᵥ x = aeval B p' *ᵥ x →
      aeval B (p * q) *ᵥ x = aeval B (p' * q) *ᵥ x := by
    intro p p' q h
    rw [mul_comm p q, mul_comm p' q, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  rw [betaF_poly B x Bs hBs, betaF_poly B x Bs hBs, key _ _ _ hBu]
  have := key _ _ (pOf Bs u) hBv
  rw [mul_comm (pOf Bs u) (pOf Bs (B *ᵥ v)), this]
  congr 2
  ring_nf

theorem Qmat_mul_P (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) :
    Qmat Bs * Matrix.of (fun i j => Bs j i) = 1 := by
  ext i j
  have := congrFun (Qmat_mulVec Bs (Bs j)) i
  rw [Module.Basis.repr_self] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have h2 : (Qmat Bs *ᵥ Bs j) i = ∑ k, Qmat Bs i k * Bs j k := rfl
  rw [← h2, this]
  simp [Finsupp.single_apply, eq_comm]

theorem hseq_lt (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) (m : ℕ) (hm : m < n) :
    hseq B x Bs m = if m = n - 1 then 1 else 0 := by
  have : B ^ m *ᵥ x = Bs ⟨m, hm⟩ := (hBs ⟨m, hm⟩).symm
  rw [hseq, this, phiL, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : m = n - 1
  · have hl : (⟨m, hm⟩ : Fin n) = lastIdx n := Fin.ext h
    rw [if_pos hl, if_pos h]
  · have hl : (⟨m, hm⟩ : Fin n) ≠ lastIdx n := fun h' => h (by simpa [lastIdx] using congrArg Fin.val h')
    rw [if_neg hl, if_neg h]

theorem Hmat_unit (hBs : ∀ j, Bs j = B ^ (j : ℕ) *ᵥ x) : IsUnit (Hmat B x Bs).det := by
  set Hr : Matrix (Fin n) (Fin n) K := (Hmat B x Bs).submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) with hHr
  have hlow : Hr.IsLowerTriangular := by
    intro i j hij
    simp only [hHr, Hmat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    have hlt : (i : ℕ) + ((Fin.revPerm j : Fin n) : ℕ) < n - 1 := by
      have : ((Fin.revPerm j : Fin n) : ℕ) = n - (j + 1) := by simp [Fin.val_rev]
      have h1 := i.2; have h2 := j.2
      have : (i : ℕ) < j := hij
      omega
    rw [hseq_lt B x Bs hBs _ (by omega), if_neg (by omega)]
  have hdiag : ∀ i, Hr i i = 1 := by
    intro i
    simp only [hHr, Hmat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    have : ((Fin.revPerm i : Fin n) : ℕ) = n - (i + 1) := by simp [Fin.val_rev]
    have h1 := i.2
    rw [hseq_lt B x Bs hBs _ (by omega), if_pos (by omega)]
  have hdet : Hr.det = 1 := by
    rw [Matrix.det_of_lowerTriangular Hr hlow]
    exact Finset.prod_eq_one fun i _ => hdiag i
  have h := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin n)) (Hmat B x Bs)
  have h' : Hr.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) • (Hmat B x Bs).det := by
    rw [hHr]; simpa using h
  rw [hdet] at h'
  have hu : IsUnit ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) :=
    Units.isUnit _
  have : IsUnit ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) • (Hmat B x Bs).det) := by
    rw [← h']; exact isUnit_one
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h1 | h1 <;>
    simp [h1] at this <;> exact isUnit_iff_ne_zero.2 this

theorem exists_symm_conj_fin {n : ℕ} [NeZero n] {f : K[X]} {B : Matrix (Fin n) (Fin n) K}
    (hB : IsCyc B f) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ IsUnit S.det ∧ Bᵀ * S = S * B := by
  obtain ⟨x, Bs, hBs⟩ := cyc_basis' hB
  set Q := Qmat Bs with hQ
  set H := Hmat B x Bs with hH
  refine ⟨Qᵀ * H * Q, ?_, ?_, ?_⟩
  · have hHs : Hᵀ = H := by ext i j; simp [hH, Hmat, add_comm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hHs, Matrix.transpose_transpose, Matrix.mul_assoc]
  · have hQu : IsUnit Q.det := by
      have := congrArg Matrix.det (Qmat_mul_P B x Bs hBs)
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact isUnit_iff_exists_inv.2 ⟨_, this⟩
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hQu.mul (Hmat_unit B x Bs hBs)).mul hQu
  · have hform : ∀ u v, u ⬝ᵥ ((Qᵀ * H * Q) *ᵥ v) = betaF B x Bs u v := by
      intro u v
      rw [betaF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    ext i j
    have h1 := hform (Pi.single i 1) (Pi.single j 1)
    have h2 := betaF_B B x Bs hBs (Pi.single i 1) (Pi.single j 1)
    have e1 : (Pi.single i 1 : Fin n → K) ⬝ᵥ ((Bᵀ * (Qᵀ * H * Q)) *ᵥ Pi.single j 1) =
        betaF B x Bs (B *ᵥ Pi.single i 1) (Pi.single j 1) := by
      rw [← hform, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have e2 : (Pi.single i 1 : Fin n → K) ⬝ᵥ (((Qᵀ * H * Q) * B) *ᵥ Pi.single j 1) =
        betaF B x Bs (Pi.single i 1) (B *ᵥ Pi.single j 1) := by
      rw [← hform, ← Matrix.mulVec_mulVec]
    have := e1.trans (h2.trans e2.symm)
    simpa using this

end Core


section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A cyclic matrix is symmetrically similar to its transpose** (`Bᵀ S = S B`). -/
theorem exists_symm_conj_transpose_aux {f : K[X]} {B : Matrix ι ι K} (hB : IsCyc B f) :
    ∃ S : Matrix ι ι K, Sᵀ = S ∧ IsUnit S.det ∧ Bᵀ * S = S * B := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    refine ⟨1, by simp, by simp, ?_⟩
    ext i; exact isEmptyElim i
  · set n := Fintype.card ι with hn
    haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.1 hpos⟩
    let e : ι ≃ Fin n := Fintype.equivFin ι
    have hB' : IsCyc (Matrix.reindex e e B) f := isCyc_reindex e hB
    obtain ⟨S', h1, h2, h3⟩ := exists_symm_conj_fin hB'
    let R := Matrix.reindexAlgEquiv K K e
    refine ⟨R.symm S', ?_, ?_, ?_⟩
    · apply R.injective
      show R (R.symm S')ᵀ = R (R.symm S')
      rw [AlgEquiv.apply_symm_apply]
      have : (R.symm S')ᵀ = R.symm S'ᵀ := by
        simp [R, Matrix.reindexAlgEquiv_symm, Matrix.transpose_reindex]
      rw [this, AlgEquiv.apply_symm_apply, h1]
    · have : (R.symm S').det = S'.det := by
        simp [R, Matrix.reindexAlgEquiv_symm, Matrix.det_reindex_self]
      rw [this]; exact h2
    · apply R.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      have : R Bᵀ = (R B)ᵀ := by simp [R, Matrix.reindexAlgEquiv_apply, Matrix.transpose_reindex]
      rw [this]
      exact h3

/-- **`B` cyclic ⇒ `Bᵀ = S B S⁻¹` with `S` symmetric invertible.** -/
theorem exists_symm_conj_transpose {f : K[X]} {B : Matrix ι ι K} (hB : IsCyc B f) :
    ∃ S : Matrix ι ι K, Sᵀ = S ∧ IsUnit S.det ∧ Bᵀ = S * B * S⁻¹ := by
  obtain ⟨S, h1, h2, h3⟩ := exists_symm_conj_transpose_aux hB
  refine ⟨S, h1, h2, ?_⟩
  rw [← h3, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]

end General

/-- **Siegel regularity transfers to the transpose for cyclic `s`** (`C = S⁻¹ B S⁻¹`).  The hypothesis and
conclusion are `GLF.SiegelRegular s` and `GLF.SiegelRegular sᵀ` of `GLFactor/Statements.lean`, unfolded
(`Statements.lean` is not imported to keep this file light). -/
theorem siegelRegular_transpose {K : Type} [Field K] {n : ℕ} {f : K[X]} {s : Matrix (Fin n) (Fin n) K}
    (hs : IsCyc s f)
    (hreg : ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → s * B * sᵀ = B → B = 0) :
    ∀ B : Matrix (Fin n) (Fin n) K, Bᵀ = B → sᵀ * B * sᵀᵀ = B → B = 0 := by
  obtain ⟨S, hSs, hSu, h3⟩ := exists_symm_conj_transpose hs
  intro B' hB' hfix
  rw [Matrix.transpose_transpose] at hfix
  have hS1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSu
  have hS2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSu
  have hSiT : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSs]
  have hM : s * S⁻¹ = S⁻¹ * sᵀ := by
    rw [h3]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹ S, hS2, Matrix.one_mul]
  have hC : s * (S⁻¹ * B' * S⁻¹) * sᵀ = S⁻¹ * B' * S⁻¹ := by
    have e1 : s * (S⁻¹ * B' * S⁻¹) * sᵀ = (s * S⁻¹) * B' * (S⁻¹ * sᵀ) := by
      rw [h3]
      simp only [Matrix.mul_assoc]
    rw [e1]
    calc (s * S⁻¹) * B' * (S⁻¹ * sᵀ) = (S⁻¹ * sᵀ) * B' * (s * S⁻¹) := by rw [← hM]
      _ = S⁻¹ * (sᵀ * B' * s) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * B' * S⁻¹ := by rw [hfix]
  have hC0 := hreg (S⁻¹ * B' * S⁻¹) (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSiT, hB', Matrix.mul_assoc]) hC
  have : B' = S * (S⁻¹ * B' * S⁻¹) * S := by
    calc B' = (S * S⁻¹) * B' * (S⁻¹ * S) := by rw [hS1, hS2]; simp
      _ = S * (S⁻¹ * B' * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  rw [this, hC0]; simp

end CFSG.LeanEval.Ore.GLCore
