module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Nielsen N1(e): reduction of a non-primary matrix to block-diagonal form, and Sylvester

* `blockTri_conj_blockDiag`: `fromBlocks P₁ C 0 P₂ ~ fromBlocks P₁ 0 0 P₂` if the characteristic
  polynomials of `P₁`, `P₂` are coprime.
* `nonPrimary_conj_blockDiag`: primary decomposition.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix

variable {K : Type*} [Field K]

section Sylvester

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `Y c = e Y` with coprime characteristic polynomials of `c`, `e` forces `Y = 0`
(Cayley–Hamilton + Bezout), for rectangular `Y`. -/
theorem sylv_zero (c : Matrix n n K) (e : Matrix m m K) (Y : Matrix m n K)
    (hcop : IsCoprime c.charpoly e.charpoly) (h : Y * c = e * Y) : Y = 0 := by
  have hpow : ∀ k : ℕ, Y * c ^ k = e ^ k * Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  have hpoly : ∀ p : K[X], Y * aeval c p = aeval e p * Y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial k a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, hpow]
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : aeval e u * aeval e c.charpoly = 1 := by
    have := congrArg (aeval e) huv
    simpa [Matrix.aeval_self_charpoly] using this
  have h2 : aeval e c.charpoly * Y = 0 := by
    rw [← hpoly, Matrix.aeval_self_charpoly, Matrix.mul_zero]
  calc Y = (aeval e u * aeval e c.charpoly) * Y := by rw [h1, Matrix.one_mul]
    _ = aeval e u * (aeval e c.charpoly * Y) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.mul_zero]

theorem blockTri_conj_blockDiag (P₁ : Matrix m m K) (P₂ : Matrix n n K) (C : Matrix m n K)
    (hcop : IsCoprime P₁.charpoly P₂.charpoly) :
    ∃ Q Qi : Matrix (m ⊕ n) (m ⊕ n) K, Q * Qi = 1 ∧ Qi * Q = 1 ∧
      Matrix.fromBlocks P₁ C 0 P₂ = Q * Matrix.fromBlocks P₁ 0 0 P₂ * Qi := by
  let Φ : Matrix m n K →ₗ[K] Matrix m n K :=
    { toFun := fun Y => P₁ * Y - Y * P₂
      map_add' := fun Y Z => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun a Y => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    have hY' : P₁ * Y - Y * P₂ = 0 := hY
    exact sylv_zero P₂ P₁ Y hcop.symm (by rw [← sub_eq_zero]; rw [← neg_sub, hY', neg_zero])
  have hsurj := (LinearMap.injective_iff_surjective (f := Φ)).1 hinj
  obtain ⟨Y, hY⟩ := hsurj (-C)
  have hY' : P₁ * Y - Y * P₂ = -C := hY
  refine ⟨Matrix.fromBlocks 1 Y 0 1, Matrix.fromBlocks 1 (-Y) 0 1, ?_, ?_, ?_⟩
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg]
    congr 1
    · rw [← neg_neg C, ← hY']; abel
    · simp

end Sylvester

section Coprime

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `r(N)` invertible implies `IsCoprime (charpoly N) r` (via an algebraic closure) -/
theorem isCoprime_charpoly_of_isUnit_aeval (N : Matrix n n K) (r : K[X])
    (h : IsUnit (aeval N r)) : IsCoprime N.charpoly r := by
  classical
  let L := AlgebraicClosure K
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
  intro a
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  let φ : Matrix n n K →ₐ[K] Matrix n n L := (Algebra.ofId K L).mapMatrix
  let NL : Matrix n n L := φ N
  have hch : NL.charpoly.eval a = 0 := by
    have : NL.charpoly = N.charpoly.map (algebraMap K L) := Matrix.charpoly_map N (algebraMap K L)
    rw [this, eval_map_algebraMap]; exact h1
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  have hNv : NL *ᵥ v = a • v := by
    have : (Matrix.scalar n a - NL) *ᵥ v = a • v - NL *ᵥ v := by
      rw [Matrix.sub_mulVec]; simp [Matrix.scalar_apply]
    rw [this] at hv
    exact (sub_eq_zero.1 hv).symm
  have hpowv : ∀ k : ℕ, (NL ^ k) *ᵥ v = a ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hpoly : ∀ s : K[X], aeval NL s *ᵥ v = aeval a s • v := by
    intro s
    induction s using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
    | monomial k c =>
      have e1 : aeval NL (monomial k c) = c • NL ^ k := by rw [aeval_monomial, ← Algebra.smul_def]
      have e2 : aeval a (monomial k c) = c • a ^ k := by rw [aeval_monomial, ← Algebra.smul_def]
      rw [e1, e2, Matrix.smul_mulVec, hpowv, smul_assoc]
  have hr : aeval NL r = φ (aeval N r) := Polynomial.aeval_algHom_apply φ N r
  have hunit : IsUnit (aeval NL r) := by rw [hr]; exact h.map φ
  have := hpoly r
  rw [h2, zero_smul] at this
  have hz : v = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have : (↑u⁻¹ : Matrix n n L) *ᵥ ((u : Matrix n n L) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
    rw [← this, hu, ‹aeval NL r *ᵥ v = 0›, Matrix.mulVec_zero]
  exact hv0 hz

end Coprime

section FromBlocks

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem fromBlocks_diag_pow (A : Matrix a a K) (B : Matrix b b K) (k : ℕ) :
    Matrix.fromBlocks A 0 0 B ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem aeval_fromBlocks_diag (A : Matrix a a K) (B : Matrix b b K) (s : K[X]) :
    aeval (Matrix.fromBlocks A 0 0 B) s = Matrix.fromBlocks (aeval A s) 0 0 (aeval B s) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, Matrix.fromBlocks_add]; simp
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, fromBlocks_diag_pow]
    ext (i | i) (j | j) <;> simp [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]

end FromBlocks

section Primary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem aeval_toLin' (M : Matrix ι ι K) (s : K[X]) :
    aeval (Matrix.toLin' M) s = Matrix.toLin' (aeval M s) := by
  have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := ι)).toAlgHom M s
  exact this

theorem primary_compl (M : Matrix ι ι K) (p r : K[X]) (hcop : IsCoprime p r)
    (hM : M.charpoly = p * r) :
    IsCompl (LinearMap.ker (aeval (Matrix.toLin' M) p)) (LinearMap.ker (aeval (Matrix.toLin' M) r)) := by
  refine ⟨Polynomial.disjoint_ker_aeval_of_isCoprime _ hcop, ?_⟩
  rw [codisjoint_iff, Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hcop, ← hM, aeval_toLin',
    Matrix.aeval_self_charpoly]
  simp

theorem ker_aeval_invariant (f : Module.End K (ι → K)) (s : K[X]) (x : ι → K)
    (hx : x ∈ LinearMap.ker (aeval f s)) : f x ∈ LinearMap.ker (aeval f s) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have h1 : aeval f s * f = f * aeval f s := by
    have := congrArg (aeval f) (mul_comm s X)
    simpa [map_mul, aeval_X] using this
  have := congrArg (fun g => g x) h1
  simp only [Module.End.mul_apply] at this
  rw [this, hx, map_zero]

/-- primary decomposition in matrix form (block data, not yet identified with `p`, `r`) -/
theorem decomp_basis (M : Matrix ι ι K) (p r : K[X]) (hcop : IsCoprime p r)
    (hM : M.charpoly = p * r) :
    ∃ (d1 d2 : ℕ) (e : Fin d1 ⊕ Fin d2 ≃ ι) (P Pi : Matrix ι ι K)
      (M₁ : Matrix (Fin d1) (Fin d1) K) (M₂ : Matrix (Fin d2) (Fin d2) K),
      P * Pi = 1 ∧ Pi * P = 1 ∧
      M = P * Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) * Pi ∧
      aeval M₁ p = 0 ∧ aeval M₂ r = 0 := by
  classical
  set f : Module.End K (ι → K) := Matrix.toLin' M with hf
  have hc := primary_compl M p r hcop hM
  set W1 := LinearMap.ker (aeval f p) with hW1
  set W2 := LinearMap.ker (aeval f r) with hW2
  set ψ := Submodule.prodEquivOfIsCompl W1 W2 hc with hψ
  let bW1 := Module.finBasis K W1
  let bW2 := Module.finBasis K W2
  let b := (bW1.prod bW2).map ψ
  have hcard : Fintype.card (Fin (Module.finrank K W1) ⊕ Fin (Module.finrank K W2)) = Fintype.card ι := by
    have h1 := LinearEquiv.finrank_eq ψ
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h1
    simpa using h1
  let e : Fin (Module.finrank K W1) ⊕ Fin (Module.finrank K W2) ≃ ι := Fintype.equivOfCardEq hcard
  let bι : Module.Basis ι K (ι → K) := b.reindex e
  let D : Matrix ι ι K := LinearMap.toMatrix bι bι f
  let std : Module.Basis ι K (ι → K) := Pi.basisFun K ι
  let P : Matrix ι ι K := std.toMatrix bι
  let Pi' : Matrix ι ι K := bι.toMatrix std
  have hPP : P * Pi' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip std bι
  have hPP' : Pi' * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bι std
  have hMD : M = P * D * Pi' := by
    have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix std bι std bι f
    rw [LinearMap.toMatrix_eq_toMatrix', hf, LinearMap.toMatrix'_toLin'] at this
    exact this.symm
  have hs2 : ∀ (v : ι → K) (hv : v ∈ W2), ψ.symm v = (0, ⟨v, hv⟩) := fun v hv =>
    ψ.symm_apply_eq.2 (by simp [hψ])
  have hs1 : ∀ (v : ι → K) (hv : v ∈ W1), ψ.symm v = (⟨v, hv⟩, 0) := fun v hv =>
    ψ.symm_apply_eq.2 (by simp [hψ])
  have hrepr_l : ∀ (v : ι → K) (hv : v ∈ W2) (i : Fin (Module.finrank K W1)),
      b.repr v (Sum.inl i) = 0 := by
    intro v hv i
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [hs2 v hv]
    simp
  have hrepr_r : ∀ (v : ι → K) (hv : v ∈ W1) (j : Fin (Module.finrank K W2)),
      b.repr v (Sum.inr j) = 0 := by
    intro v hv j
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [hs1 v hv]
    simp
  have hbl : ∀ i, b (Sum.inl i) ∈ W1 := fun i => by
    have : b (Sum.inl i) = ((bW1 i : W1) : ι → K) := by simp [b, hψ]
    rw [this]; exact (bW1 i).2
  have hbr : ∀ j, b (Sum.inr j) ∈ W2 := fun j => by
    have : b (Sum.inr j) = ((bW2 j : W2) : ι → K) := by simp [b, hψ]
    rw [this]; exact (bW2 j).2
  have hDentry : ∀ s t, D (e s) (e t) = b.repr (f (b t)) s := by
    intro s t
    simp [D, LinearMap.toMatrix_apply, bι, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  let M₁ : Matrix (Fin (Module.finrank K W1)) (Fin (Module.finrank K W1)) K :=
    fun i k => D (e (Sum.inl i)) (e (Sum.inl k))
  let M₂ : Matrix (Fin (Module.finrank K W2)) (Fin (Module.finrank K W2)) K :=
    fun i k => D (e (Sum.inr i)) (e (Sum.inr k))
  have hf1 : ∀ x ∈ W1, f x ∈ W1 := fun x hx => ker_aeval_invariant f p x hx
  have hf2 : ∀ x ∈ W2, f x ∈ W2 := fun x hx => ker_aeval_invariant f r x hx
  have hD : D = Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) := by
    ext x y
    obtain ⟨s, rfl⟩ := e.surjective x
    obtain ⟨t, rfl⟩ := e.surjective y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases s with i | i <;> rcases t with k | k
    · rfl
    · rw [hDentry]; simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hrepr_l _ (hf2 _ (hbr k)) i
    · rw [hDentry]; simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hrepr_r _ (hf1 _ (hbl k)) i
    · rfl
  have hDa : ∀ s : K[X], aeval D s = LinearMap.toMatrix bι bι (aeval f s) := fun s =>
    Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bι).toAlgHom f s
  have hDb : ∀ s : K[X], aeval D s =
      Matrix.reindex e e (Matrix.fromBlocks (aeval M₁ s) 0 0 (aeval M₂ s)) := by
    intro s
    have h := Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv K K e).toAlgHom
      (Matrix.fromBlocks M₁ 0 0 M₂) s
    rw [hD]
    simpa [aeval_fromBlocks_diag] using h
  refine ⟨_, _, e, P, Pi', M₁, M₂, hPP, hPP', ?_, ?_, ?_⟩
  · rw [← hD]; exact hMD
  · ext i k
    have h1 := congrFun (congrFun (hDb p) (e (Sum.inl i))) (e (Sum.inl k))
    rw [hDa, LinearMap.toMatrix_apply] at h1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁] at h1
    have h0 : (aeval f p) (bι (e (Sum.inl k))) = 0 := by
      have : bι (e (Sum.inl k)) = b (Sum.inl k) := by simp [bι, Module.Basis.reindex_apply]
      rw [this]; exact LinearMap.mem_ker.1 (hbl k)
    rw [h0, map_zero] at h1
    simpa using h1.symm
  · ext i k
    have h1 := congrFun (congrFun (hDb r) (e (Sum.inr i))) (e (Sum.inr k))
    rw [hDa, LinearMap.toMatrix_apply] at h1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂] at h1
    have h0 : (aeval f r) (bι (e (Sum.inr k))) = 0 := by
      have : bι (e (Sum.inr k)) = b (Sum.inr k) := by simp [bι, Module.Basis.reindex_apply]
      rw [this]; exact LinearMap.mem_ker.1 (hbr k)
    rw [h0, map_zero] at h1
    simpa using h1.symm

theorem isUnit_aeval_of_coprime {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n K)
    (p r : K[X]) (hcop : IsCoprime p r) (hp : aeval N p = 0) : IsUnit (aeval N r) := by
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : aeval N v * aeval N r = 1 := by
    have := congrArg (aeval N) huv
    simpa [hp] using this
  have h2 : aeval N r * aeval N v = 1 := by
    rw [← map_mul, mul_comm, map_mul, h1]
  exact ⟨⟨aeval N r, aeval N v, h2, h1⟩, rfl⟩

/-- **N1(e)**: a matrix whose characteristic polynomial splits into coprime monic factors
`p * r` is similar to a block-diagonal matrix with blocks of characteristic polynomials `p`, `r`. -/
theorem nonPrimary_conj_blockDiag {M : Matrix ι ι K} {p r : K[X]} (hcop : IsCoprime p r)
    (hpm : p.Monic) (hp : 0 < p.natDegree) (hr : 0 < r.natDegree) (hM : M.charpoly = p * r) :
    ∃ (e : Fin p.natDegree ⊕ Fin r.natDegree ≃ ι) (P Pi : Matrix ι ι K)
      (M₁ : Matrix (Fin p.natDegree) (Fin p.natDegree) K)
      (M₂ : Matrix (Fin r.natDegree) (Fin r.natDegree) K),
      P * Pi = 1 ∧ Pi * P = 1 ∧
      M = P * Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) * Pi ∧
      M₁.charpoly = p ∧ M₂.charpoly = r := by
  classical
  obtain ⟨d1, d2, e, P, Pi, M₁, M₂, hPP, hPP', hMeq, hp0, hr0⟩ := decomp_basis M p r hcop hM
  have hrm : r.Monic := hpm.of_mul_monic_left (hM ▸ Matrix.charpoly_monic M)
  -- characteristic polynomial of the blocks
  have hch : M.charpoly = M₁.charpoly * M₂.charpoly := by
    let Pu : (Matrix ι ι K)ˣ := ⟨P, Pi, hPP, hPP'⟩
    have h1 := Matrix.charpoly_units_conj Pu (Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂))
    have h2 : ((Pu : Matrix ι ι K) * Matrix.reindex e e (Matrix.fromBlocks M₁ 0 0 M₂) *
        (Pu : Matrix ι ι K)⁻¹) = M := by
      rw [hMeq, Matrix.inv_eq_right_inv (show (Pu : Matrix ι ι K) * Pi = 1 from hPP)]
    rw [← h2, h1, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hcop1 : IsCoprime M₁.charpoly r :=
    isCoprime_charpoly_of_isUnit_aeval M₁ r (isUnit_aeval_of_coprime M₁ p r hcop hp0)
  have hcop2 : IsCoprime M₂.charpoly p :=
    isCoprime_charpoly_of_isUnit_aeval M₂ p (isUnit_aeval_of_coprime M₂ r p hcop.symm hr0)
  have hd1 : M₁.charpoly ∣ p := by
    have : M₁.charpoly ∣ p * r := ⟨M₂.charpoly, by rw [← hM, hch]⟩
    exact hcop1.dvd_of_dvd_mul_right this
  have hd2 : M₂.charpoly ∣ r := by
    have : M₂.charpoly ∣ p * r := ⟨M₁.charpoly, by rw [← hM, hch, mul_comm]⟩
    exact hcop2.dvd_of_dvd_mul_left this
  have hp0' : p ≠ 0 := hpm.ne_zero
  have hr0' : r ≠ 0 := hrm.ne_zero
  have hdeg : (p * r).natDegree = M₁.charpoly.natDegree + M₂.charpoly.natDegree := by
    rw [← hM, hch, natDegree_mul (Matrix.charpoly_monic M₁).ne_zero (Matrix.charpoly_monic M₂).ne_zero]
  rw [natDegree_mul hp0' hr0'] at hdeg
  have le1 := natDegree_le_of_dvd hd1 hp0'
  have le2 := natDegree_le_of_dvd hd2 hr0'
  have e1 : M₁.charpoly = p :=
    eq_of_monic_of_dvd_of_natDegree_le (p := M₁.charpoly) (q := p) (Matrix.charpoly_monic M₁) hpm hd1 (by omega) |>.symm
  have e2 : M₂.charpoly = r :=
    eq_of_monic_of_dvd_of_natDegree_le (p := M₂.charpoly) (q := r) (Matrix.charpoly_monic M₂) hrm hd2 (by omega) |>.symm
  have n1 : d1 = p.natDegree := by
    rw [← e1, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have n2 : d2 = r.natDegree := by
    rw [← e2, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  subst n1 n2
  exact ⟨e, P, Pi, M₁, M₂, hPP, hPP', hMeq, e1, e2⟩

end Primary

end CFSG.LeanEval.Ore.GLNielsen
