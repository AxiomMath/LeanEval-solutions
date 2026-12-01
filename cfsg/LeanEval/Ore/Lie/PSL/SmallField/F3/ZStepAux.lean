module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.GLCore.Bridge
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import LeanEval.Ore.Lie.PSL.CyclicFactor

/-!
Helpers for `stepZ`: the block-triangular matrix `rblk 1 0 c N` is cyclic when `N` is cyclic with
`(X-1) ∣ charpoly N` and `c ∉ im (N - 1)`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial CFSG.LeanEval.Ore.F2 CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {m : ℕ}

theorem charpoly_rblk_lower (c : Fin m → K) (N : Matrix (Fin m) (Fin m) K) :
    (rblk (1 : K) 0 c N).charpoly = (X - 1) * N.charpoly := by
  have hz : ∀ j : Fin m, (rblk (1 : K) 0 c N).charmatrix 0 j.succ = 0 := by
    intro j
    rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]; simp
  have hsub : ((rblk (1 : K) 0 c N).charmatrix).submatrix Fin.succ Fin.succ = N.charmatrix := by
    refine Matrix.ext fun i j => ?_
    show (rblk (1 : K) 0 c N).charmatrix i.succ j.succ = N.charmatrix i j
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix_apply_eq]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (fun h' => h (Fin.succ_injective _ h'))]
      simp [Matrix.charmatrix_apply_ne _ _ _ h]
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ => by rw [hz j]; simp), add_zero]
  simp only [Fin.succAbove_zero, hsub, Matrix.charpoly]
  simp [Matrix.charmatrix_apply_eq]

theorem rblk_mulVec_cons (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) (y : K)
    (x : Fin m → K) :
    rblk a r c D *ᵥ (Fin.cons y x : Fin (m + 1) → K) =
      Fin.cons (a * y + r ⬝ᵥ x) (y • c + D *ᵥ x) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, add_comm, mul_comm]


theorem rblk_pow_cons (c : Fin m → K) (N : Matrix (Fin m) (Fin m) K) (k : ℕ) (x : Fin m → K) :
    (rblk (1 : K) 0 c N) ^ k *ᵥ (Fin.cons 0 x : Fin (m + 1) → K) = Fin.cons 0 (N ^ k *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, rblk_mulVec_cons, pow_succ', ← Matrix.mulVec_mulVec]
    simp

theorem aeval_rblk_cons (c : Fin m → K) (N : Matrix (Fin m) (Fin m) K) (p : K[X])
    (x : Fin m → K) :
    aeval (rblk (1 : K) 0 c N) p *ᵥ (Fin.cons 0 x : Fin (m + 1) → K) =
      Fin.cons 0 (aeval N p *ᵥ x) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_mulVec, Matrix.sum_mulVec]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.smul_mulVec, rblk_pow_cons, Finset.sum_apply]
  · simp [Matrix.smul_mulVec, rblk_pow_cons, Finset.sum_apply]

theorem mulVec_eq_zero_iff_zero (A : Matrix (Fin m) (Fin m) K) (h : ∀ x, A *ᵥ x = 0) : A = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this


theorem isCyc_rblk_lower {g g1 : K[X]} (N : Matrix (Fin m) (Fin m) K) (hN : IsCyc N g)
    (hg : g = (X - 1) * g1) (c : Fin m → K) (hc : c ∉ LinearMap.range (N - 1).mulVecLin) :
    IsCyc (rblk (1 : K) 0 c N) ((X - 1) * g) := by
  have hcp : (rblk (1 : K) 0 c N).charpoly = (X - 1) * g := by
    rw [charpoly_rblk_lower, hN.1]
  refine ⟨hcp, ?_⟩
  set M := rblk (1 : K) 0 c N with hM
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral _
  have hmon : ((X - 1) * g : K[X]).Monic := (monic_X_sub_C (1 : K)).mul hN.monic
  have hdvd1 : minpoly K M ∣ (X - 1) * g := by
    rw [← hcp]; exact Matrix.minpoly_dvd_charpoly M
  have hNh : aeval N (minpoly K M) = 0 := by
    apply mulVec_eq_zero_iff_zero
    intro x
    have h1 := aeval_rblk_cons c N (minpoly K M) x
    rw [minpoly.aeval K M, Matrix.zero_mulVec] at h1
    ext i
    have := congrFun h1 i.succ
    simpa using this.symm
  obtain ⟨t, ht⟩ := hN.dvd hNh
  obtain ⟨v, hvann, hvspan⟩ := hN.exists_vec
  obtain ⟨P, hP⟩ := hvspan c
  have hg10 : g1 ≠ 0 := by
    rintro rfl
    exact hN.monic.ne_zero (by simp [hg])
  have hX : Prime (X - 1 : K[X]) := by simpa using prime_X_sub_C (1 : K)
  -- evaluate `h(M)` on `e₀`
  have hMe : (M - 1) *ᵥ (Fin.cons 1 0 : Fin (m + 1) → K) = Fin.cons 0 c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM, rblk_mulVec_cons]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hh : minpoly K M = (g1 * t) * (X - 1) := by rw [ht, hg]; ring
  have hz : aeval N (g1 * t) *ᵥ c = 0 := by
    have h0 : aeval M (minpoly K M) *ᵥ (Fin.cons 1 0 : Fin (m + 1) → K) = 0 := by
      rw [minpoly.aeval K M, Matrix.zero_mulVec]
    rw [hh, map_mul, map_sub, aeval_X, map_one, ← Matrix.mulVec_mulVec, hMe,
      aeval_rblk_cons] at h0
    ext i
    have := congrFun h0 i.succ
    simpa using this
  have hdv : g ∣ g1 * t * P := by
    apply hvann
    rw [map_mul, ← Matrix.mulVec_mulVec, hP, hz]
  have e1 : g1 * t * P = g1 * (t * P) := by ring
  have e2 : g = g1 * (X - 1) := by rw [hg]; ring
  rw [e1, e2] at hdv
  have hdv2 : (X - 1) ∣ t * P := (mul_dvd_mul_iff_left hg10).1 hdv
  rcases hX.dvd_or_dvd hdv2 with ⟨t1, ht1⟩ | ⟨P1, hP1⟩
  · have : (X - 1) * g ∣ minpoly K M := ⟨t1, by rw [ht, ht1]; ring⟩
    exact eq_of_monic_of_associated (minpoly.monic hint) hmon (associated_of_dvd_dvd hdvd1 this)
  · exfalso
    apply hc
    refine ⟨aeval N P1 *ᵥ v, ?_⟩
    show (N - 1) *ᵥ (aeval N P1 *ᵥ v) = c
    rw [Matrix.mulVec_mulVec, ← hP, hP1, map_mul, map_sub, aeval_X, map_one]


theorem ann_of_cyclicVec {N : Matrix (Fin m) (Fin m) K} {v : Fin m → K}
    (hv : CFSG.LeanEval.Ore.IsCyclicVec N v) (p : K[X]) (hp : aeval N p *ᵥ v = 0) :
    N.charpoly ∣ p := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : N.charpoly = 1 := by simp [Matrix.charpoly, Matrix.det_isEmpty]
    rw [this]; exact one_dvd _
  have hunit := CFSG.LeanEval.Ore.isUnit_krylovMat N v hv
  set r := p %ₘ N.charpoly with hr
  have hdeg : N.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hrdeg : r.natDegree < m := by
    have hne : N.charpoly ≠ 1 := by
      intro h; rw [h, natDegree_one] at hdeg; omega
    rw [← hdeg]
    exact natDegree_modByMonic_lt p N.charpoly_monic hne
  have hPr : aeval N p = aeval N r := by
    have := modByMonic_add_div p N.charpoly
    conv_lhs => rw [← this]
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  have key : aeval N r *ᵥ v = CFSG.LeanEval.Ore.krylovMat N v *ᵥ (fun k : Fin m => r.coeff k) := by
    rw [aeval_eq_sum_range' hrdeg, Matrix.sum_mulVec]
    ext i
    simp only [CFSG.LeanEval.Ore.krylovMat, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    exact (Eq.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      (Fin.sum_univ_eq_sum_range (fun k => r.coeff k * ∑ x_1,
        (N ^ k : Matrix (Fin m) (Fin m) K) i x_1 * v x_1) m)).symm
  rw [hPr] at hp
  rw [key] at hp
  have hz : (fun k : Fin m => r.coeff k) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero hp
  have hr0 : r = 0 := by
    ext n
    by_cases hn : n < m
    · exact congrFun hz ⟨n, hn⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact (modByMonic_eq_zero_iff_dvd N.charpoly_monic).1 hr0

theorem isCyc_of_clsZ {B : Matrix (Fin m) (Fin m) K} (h : ClsZ B) : IsCyc B B.charpoly := by
  obtain ⟨-, v, hv⟩ := h
  refine ⟨rfl, ?_⟩
  have hint : IsIntegral K B := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K B ∣ B.charpoly := Matrix.minpoly_dvd_charpoly B
  have d2 : B.charpoly ∣ minpoly K B :=
    ann_of_cyclicVec hv _ (by rw [minpoly.aeval K B, Matrix.zero_mulVec])
  exact eq_of_monic_of_associated (minpoly.monic hint) B.charpoly_monic (associated_of_dvd_dvd d1 d2)

theorem clsZ_of_isCyc {B : Matrix (Fin m) (Fin m) K} {g : K[X]} (h : IsCyc B g)
    (hg : g = (X - 1) ^ (m - 2) * (X ^ 2 + 1)) : ClsZ B := by
  refine ⟨by rw [h.1, hg], ?_⟩
  obtain ⟨v, -, hv⟩ := h.exists_vec
  exact ⟨v, hv⟩


theorem rblk_transpose (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    (rblk a r c D)ᵀ = rblk a c r Dᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem aeval_transpose' {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (p : K[X]) :
    aeval Bᵀ p = (aeval B p)ᵀ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

theorem IsCyc.transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {f : K[X]}
    (h : IsCyc B f) : IsCyc Bᵀ f := by
  refine ⟨by rw [Matrix.charpoly_transpose]; exact h.1, ?_⟩
  have hint : IsIntegral K Bᵀ := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K Bᵀ ∣ f := by
    apply minpoly.dvd
    rw [aeval_transpose', h.aeval_eq_zero, Matrix.transpose_zero]
  have d2 : f ∣ minpoly K Bᵀ := by
    apply h.dvd
    have := minpoly.aeval K Bᵀ
    rw [aeval_transpose'] at this
    simpa using congrArg Matrix.transpose this
  exact eq_of_monic_of_associated (minpoly.monic hint) h.monic (associated_of_dvd_dvd d1 d2)

theorem isCyc_rblk_upper {g g1 : K[X]} (N : Matrix (Fin m) (Fin m) K) (hN : IsCyc N g)
    (hg : g = (X - 1) * g1) (s : Fin m → K)
    (hs : ∃ f : Fin m → K, (N - 1) *ᵥ f = 0 ∧ s ⬝ᵥ f ≠ 0) :
    IsCyc (rblk (1 : K) s 0 N) ((X - 1) * g) := by
  have h := isCyc_rblk_lower Nᵀ (IsCyc.transpose hN) hg s (by
    rintro ⟨x, hx⟩
    obtain ⟨f, hf, hsf⟩ := hs
    apply hsf
    have hx' : (Nᵀ - 1) *ᵥ x = s := hx
    rw [← hx', Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose]
    have : (x ᵥ* N - x) ⬝ᵥ f = 0 := by
      rw [sub_dotProduct, ← Matrix.dotProduct_mulVec]
      have : N *ᵥ f = f := by
        have := sub_eq_zero.1 (by simpa [Matrix.sub_mulVec] using hf)
        exact this
      rw [this, sub_self]
    exact this)
  have h2 := IsCyc.transpose h
  rwa [rblk_transpose, Matrix.transpose_transpose] at h2

end CFSG.LeanEval.Ore.F3
