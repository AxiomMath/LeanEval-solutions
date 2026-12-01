module

public import LeanEval.Ore.Lie.F4.GaussH2FnShift
public import CFSG.Blueprint.ChevalleySimpleRoots

/-!
# H2′ char-free: all coefficients of `y_j(-w) Q y_j(w)` and `x_j(w) Q x_j(-w)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem natMat_yOp_negX (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    natMat τ ℤ[X] (yOp τ ℤ[X] j (-X)) a b = (Ay τ j a b).comp (-X) := by
  have h := CFSG.LieType.Steinberg.Adjoint.BaseChange.yOp (τ := τ)
    (f := (Polynomial.compRingHom (-X : ℤ[X]))) j X
  have h2 := natMat_of_baseChange h
  have e : (Polynomial.compRingHom (-X : ℤ[X])) X = -X := by simp
  rw [e] at h2
  rw [h2]
  simp [Ay, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem natMat_xOp_negX (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    natMat τ ℤ[X] (xOp τ ℤ[X] j (-X)) a b = (AxP τ j a b).comp (-X) := by
  have h := CFSG.LieType.Steinberg.Adjoint.BaseChange.xOp (τ := τ)
    (f := (Polynomial.compRingHom (-X : ℤ[X]))) j X
  have h2 := natMat_of_baseChange h
  have e : (Polynomial.compRingHom (-X : ℤ[X])) X = -X := by simp
  rw [e] at h2
  rw [h2]
  simp [AxP, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem comp_negX_coeff' (f : ℤ[X]) (n : ℕ) : (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  have : (-X : ℤ[X]) = C (-1) * X := by simp
  rw [this, comp_C_mul_X_coeff, mul_comm]

theorem Fn_alt_sum (j : Fin τ.rank) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ Finset.range (k + 1), (-1 : K) ^ p • (Fn τ K j p * Fn τ K j (k - p)) = 0 := by
  ext r c
  have h := congrArg (fun M => M r c) (congrArg (natMat τ ℤ[X])
    (yOp_neg_mul_yOp (downTransport τ) j (X : ℤ[X])))
  simp only [map_mul, map_one, Matrix.mul_apply, natMat_yOp_negX] at h
  have hy : natMat τ ℤ[X] (yOp τ ℤ[X] j X) = Ay τ j := rfl
  rw [hy] at h
  have h2 := congrArg (fun f : ℤ[X] => ((f.coeff k : ℤ) : K)) h
  simp only [finset_sum_coeff, coeff_mul, comp_negX_coeff', Matrix.one_apply] at h2
  rw [Matrix.zero_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have e0 : ((if r = c then (1 : ℤ[X]) else 0).coeff k) = 0 := by
    split_ifs <;> simp [coeff_one, Nat.pos_iff_ne_zero.1 hk, eq_comm]
  rw [e0] at h2
  push_cast at h2
  rw [Finset.sum_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fn]
  ring

theorem En_alt_sum (j : Fin τ.rank) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ Finset.range (k + 1), (-1 : K) ^ (k - p) • (En τ K j p * En τ K j (k - p)) = 0 := by
  ext r c
  have h := congrArg (fun M => M r c) (congrArg (natMat τ ℤ[X])
    (xOp_mul_xOp_neg (upTransport τ) j (X : ℤ[X])))
  simp only [map_mul, map_one, Matrix.mul_apply, natMat_xOp_negX] at h
  have hy : natMat τ ℤ[X] (xOp τ ℤ[X] j X) = AxP τ j := rfl
  rw [hy] at h
  have h2 := congrArg (fun f : ℤ[X] => ((f.coeff k : ℤ) : K)) h
  simp only [finset_sum_coeff, coeff_mul, comp_negX_coeff', Matrix.one_apply] at h2
  rw [Matrix.zero_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have e0 : ((if r = c then (1 : ℤ[X]) else 0).coeff k) = 0 := by
    split_ifs <;> simp [coeff_one, Nat.pos_iff_ne_zero.1 hk, eq_comm]
  rw [e0] at h2
  push_cast at h2
  rw [Finset.sum_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [En]
  ring

private theorem comp_negX_coeffK (f : K[X]) (n : ℕ) :
    (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  have : (-X : K[X]) = C (-1) * X := by simp
  rw [this, comp_C_mul_X_coeff, mul_comm]

theorem y_conj_matrix_poly' (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) :
    ∃ R : K[X], R.natDegree ≤ 2 * polySup τ ∧
      (∀ w : K, (Ymat j (-w) * Q * Ymat j w) r c = R.eval w) ∧
      ∀ n, R.coeff n = ∑ p ∈ Finset.range (n + 1),
        (-1 : K) ^ p * (Fn τ K j p * Q * Fn τ K j (n - p)) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (Ay τ j a b).map (Int.castRingHom K)
    with hPA
  have hdeg : ∀ a b, (PA a b).natDegree ≤ polySup τ := fun a b =>
    (natDegree_map_le).trans (natDegree_Ay_le j a b)
  have hev : ∀ a b (w : K), (PA a b).eval w = Ymat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_yUnit]
    simp only [Ymat]
  refine ⟨∑ b, ∑ a, (PA r a).comp (-X) * C (Q a b) * PA b c, ?_, fun w => ?_, fun n => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : ((PA r a).comp (-X) * C (Q a b)).natDegree ≤ polySup τ := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero, natDegree_comp]
      simpa using hdeg r a
    have h2 := hdeg b c
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]
  · simp only [finset_sum_coeff]
    have hterm : ∀ a b, ((PA r a).comp (-X) * C (Q a b) * PA b c).coeff n =
        ∑ p ∈ Finset.range (n + 1), (-1 : K) ^ p * (Fn τ K j p r a * Q a b * Fn τ K j (n - p) b c) := by
      intro a b
      rw [mul_right_comm, coeff_mul_C, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [comp_negX_coeffK, hPA, coeff_map, Fn]
      simp only [eq_intCast]
      ring
    simp only [hterm]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm,
      Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem x_conj_matrix_poly' (j : Fin τ.rank) (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (r c : Fin (nLab τ)) :
    ∃ R : K[X], R.natDegree ≤ 2 * polySupX τ ∧
      (∀ w : K, (Xmat j w * Q * Xmat j (-w)) r c = R.eval w) ∧
      ∀ n, R.coeff n = ∑ p ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - p) * (En τ K j p * Q * En τ K j (n - p)) r c := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (AxP τ j a b).map (Int.castRingHom K)
    with hPA
  have hdeg : ∀ a b, (PA a b).natDegree ≤ polySupX τ := fun a b =>
    (natDegree_map_le).trans (natDegree_AxP_le j a b)
  have hev : ∀ a b (w : K), (PA a b).eval w = Xmat j w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_xUnit]
    simp only [Xmat]
  refine ⟨∑ b, ∑ a, PA r a * C (Q a b) * (PA b c).comp (-X), ?_, fun w => ?_, fun n => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : (PA r a * C (Q a b)).natDegree ≤ polySupX τ := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero]
      exact hdeg r a
    have h2 : ((PA b c).comp (-X)).natDegree ≤ polySupX τ := by
      rw [natDegree_comp]; simpa using hdeg b c
    omega
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]
  · simp only [finset_sum_coeff]
    have hterm : ∀ a b, (PA r a * C (Q a b) * (PA b c).comp (-X)).coeff n =
        ∑ p ∈ Finset.range (n + 1),
          (-1 : K) ^ (n - p) * (En τ K j p r a * Q a b * En τ K j (n - p) b c) := by
      intro a b
      rw [mul_right_comm, coeff_mul_C, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [comp_negX_coeffK, hPA, coeff_map, En]
      simp only [eq_intCast]
      ring
    simp only [hterm]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm,
      Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

end CFSG.LeanEval.Ore.Chev
