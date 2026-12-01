module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.TPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheafPurity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreDet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreDetJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Norm of the determinant of the fibre Frobenius

Abstract ingredients for `pvFibre_norm_det`:

* `norm_det_of_trace_fibreSum`: a rank-two endomorphism `F` with `Tr F = -I_{χ_N}(r)` and
  `Tr F² = -I_{χ_{2N}}(φ r)` has `‖ι det F‖ = p^N` (Jacobi sum, `norm_fibreSum_sq_add`);
* `exists_tPt_eq`: a closed point of `T'` of degree `n` lies below some `r ∈ 𝔽_{p^n}`.
-/

@[expose] public noncomputable section

open Module

namespace DirichletWeylBound.CharSum.Sheaf

variable {p : ℕ} [Fact p.Prime]

/-- **Determinant of a rank-two Frobenius from its first two traces.** -/
theorem norm_det_of_trace_fibreSum {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hV : finrank K V = 2)
    (F : V →ₗ[K] V) (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    [Fintype (GaloisField p N)] [DecidableEq (GaloisField p N)]
    [Fintype (GaloisField p (2 * N))] [DecidableEq (GaloisField p (2 * N))]
    (r : GaloisField p N) (h0 : r ≠ 0) (h1 : r ≠ 1) (φ : GaloisField p N →+* GaloisField p (2 * N))
    (κ : ℂ) (hκ : ‖κ‖ = 1)
    (ht1 : ι (LinearMap.trace K V F) = - (κ * fibreSum (liftChar χ N) r))
    (ht2 : ι (LinearMap.trace K V (F ^ 2)) = - (κ ^ 2 * fibreSum (liftChar χ (2 * N)) (φ r))) :
    ‖ι (LinearMap.det F)‖ = (p : ℝ) ^ N := by
  classical
  let b := finBasisOfFinrankEq K V hV
  set A := LinearMap.toMatrix b b F with hA
  have e1 : LinearMap.trace K V F = A.trace := LinearMap.trace_eq_matrix_trace K b F
  have e2 : LinearMap.trace K V (F ^ 2) = (A * A).trace := by
    rw [LinearMap.trace_eq_matrix_trace K b, pow_two, LinearMap.toMatrix_mul]
  have e3 : LinearMap.det F = A.det := (LinearMap.det_toMatrix b F).symm
  have hd2 : (2 : K) * A.det = A.trace ^ 2 - (A * A).trace := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdι : ι (LinearMap.det F) =
      κ ^ 2 * (fibreSum (liftChar χ N) r ^ 2 + fibreSum (liftChar χ (2 * N)) (φ r)) / 2 := by
    have := congrArg ι hd2
    rw [map_mul, map_sub, map_pow, ← e1, ← e2, ht1, ht2, map_ofNat] at this
    rw [e3, eq_div_iff two_ne_zero]
    linear_combination this
  have hχ' : liftChar χ N ≠ 1 := by
    intro hc
    apply hχ
    ext c
    obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p N) c
    have := liftChar_apply_unit χ N u
    rw [hc, MulChar.one_apply (u.isUnit)] at this
    rw [MulChar.one_apply c.isUnit, ← hu]
    exact this.symm
  letI := φ.toAlgebra
  have hfr : Module.finrank (GaloisField p N) (GaloisField p (2 * N)) = 2 :=
    finrank_galoisField_two_mul hN φ
  have key := norm_fibreSum_sq_add (K := GaloisField p N) (L := GaloisField p (2 * N)) hfr hχ'
    h0 h1
  rw [← liftChar_two_mul_eq_normChar χ φ] at key
  have hcard : (Fintype.card (GaloisField p N) : ℝ) = (p : ℝ) ^ N := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p N (by omega)]; push_cast; rfl
  rw [hcard] at key
  have key' : ‖fibreSum (liftChar χ N) r ^ 2 + fibreSum (liftChar χ (2 * N)) (φ r)‖ =
      2 * (p : ℝ) ^ N := key
  rw [hdι, norm_div, norm_mul, norm_pow, hκ, key']
  simp

/-- The lift to `𝔽_{p^M}` of `χ` evaluated on the image of `x ≠ 0` in `𝔽_{p^N}` is the `d`-th power of the
lift to `𝔽_{p^N}` at `x`, `d = [𝔽_{p^M} : 𝔽_{p^N}]` (transitivity of norms). -/
theorem liftChar_map_pow (χ : MulChar (ZMod p) ℂ) {N M : ℕ}
    (φ : GaloisField p N →+* GaloisField p M) (x : GaloisField p N) (hx : x ≠ 0) :
    letI := φ.toAlgebra
    liftChar χ M (φ x) = liftChar χ N x ^ Module.finrank (GaloisField p N) (GaloisField p M) := by
  classical
  letI := φ.toAlgebra
  haveI : IsScalarTower (ZMod p) (GaloisField p N) (GaloisField p M) :=
    IsScalarTower.of_algebraMap_eq fun y => by
      simpa using DFunLike.congr_fun (Subsingleton.elim (algebraMap (ZMod p) (GaloisField p M))
        ((algebraMap (GaloisField p N) (GaloisField p M)).comp (algebraMap (ZMod p) (GaloisField p N)))) y
  have hφx : φ x ≠ 0 := by simpa using hx
  have h1 := liftChar_apply_unit χ M (Units.mk0 _ hφx)
  have h2 := liftChar_apply_unit χ N (Units.mk0 _ hx)
  simp only [Units.val_mk0] at h1 h2
  have h3 : Algebra.norm (ZMod p) (φ x) = Algebra.norm (ZMod p)
      (Algebra.norm (GaloisField p N) (algebraMap (GaloisField p N) (GaloisField p M) x)) :=
    (Algebra.norm_norm (R := ZMod p) (S := GaloisField p N)
      (a := algebraMap (GaloisField p N) (GaloisField p M) x)).symm
  rw [h1, h2, h3, Algebra.norm_algebraMap, map_pow, map_pow]

/-- The lift to `𝔽_{p^{2N}}` of `χ` evaluated on an image of `x ∈ 𝔽_{p^N}` is the square of the
lift to `𝔽_{p^N}` at `x` (`x ≠ 0`). -/
theorem liftChar_two_mul_map (χ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (φ : GaloisField p N →+* GaloisField p (2 * N)) (x : GaloisField p N) (hx : x ≠ 0) :
    liftChar χ (2 * N) (φ x) = liftChar χ N x ^ 2 := by
  have := liftChar_map_pow χ φ x hx
  rw [finrank_galoisField_two_mul hN φ] at this
  exact this

/-- The lift to `𝔽_{p^{N n}}` of `χ` on an image of `x ≠ 0` is the `n`-th power of the lift at `x`. -/
theorem liftChar_mul_map (χ : MulChar (ZMod p) ℂ) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (φ : GaloisField p N →+* GaloisField p (N * n)) (x : GaloisField p N) (hx : x ≠ 0) :
    liftChar χ (N * n) (φ x) = liftChar χ N x ^ n := by
  letI := φ.toAlgebra
  have h := Module.natCard_eq_pow_finrank (K := GaloisField p N) (V := GaloisField p (N * n))
  rw [GaloisField.card p (N * n) (by positivity), GaloisField.card p N (by omega), ← pow_mul] at h
  have h2 := Nat.pow_right_injective (Fact.out : p.Prime).two_le h
  have h3 : N * n = N * Module.finrank (GaloisField p N) (GaloisField p (N * n)) := by
    simpa [mul_comm] using h2
  have hd : Module.finrank (GaloisField p N) (GaloisField p (N * n)) = n :=
    (Nat.eq_of_mul_eq_mul_left (by omega) h3).symm
  exact (liftChar_map_pow χ φ x hx).trans (by rw [hd])

/-- A closed point of `T'` of degree `n ≥ 1` lies below some `r ∈ 𝔽_{p^n} ∖ {0,1}`. -/
theorem exists_tPt_eq {n : ℕ} (hn : 1 ≤ n) (w : closedPoints (tScheme p))
    (hdeg : Stacks.EtaleCohomology.residueDegree (tStructure p) w.1 = n) :
    ∃ (r : GaloisField p n) (hr : r * (r - 1) ≠ 0), tPt r hr = w := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have h := card_tFibre (p := p) (n := n) w
  rw [hdeg, if_pos dvd_rfl] at h
  have : (tFibre (n := n) w).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r, hr⟩ := this
  have hr' := (Finset.mem_filter.1 hr).2
  exact ⟨r, hr'.choose, hr'.choose_spec⟩

end DirichletWeylBound.CharSum.Sheaf
