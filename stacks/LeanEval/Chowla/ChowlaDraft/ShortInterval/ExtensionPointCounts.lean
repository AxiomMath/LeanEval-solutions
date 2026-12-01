
import Mathlib
import LeanEval.Chowla.ChowlaDraft.ForMathlib.MultisetEsymm
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletPowerSums
import LeanEval.Chowla.ChowlaDraft.DirichletExtensionTraceReduction
import LeanEval.Chowla.ChowlaDraft.NormLinearTensor
import LeanEval.Chowla.ChowlaDraft.NormCharacterPullback
import LeanEval.Chowla.ChowlaDraft.FiniteReducedNormSurjective
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormCharacter
import LeanEval.Chowla.ChowlaDraft.SquarefreeTensorNormSurjective

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Point counts of the monic and central intervals over all finite extensions

For `g` monic squarefree over a finite field `F` of odd characteristic and `K / F` a finite field
extension, `χ_K(f) = quadraticChar K (Algebra.norm K (f mod g))`. We show that the monic sums of `χ_K`
are the coefficients of `∏ (1 - α_i ^ n v)` where `L_F(u) = ∏ (1 - α_i u)`, `n = [K : F]`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped Classical

section Quadratic

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [Fintype K] [Fintype M]

/-- The quadratic character of the norm is the quadratic character upstairs. -/
theorem quadraticChar_norm_eq (hK : ringChar K ≠ 2) (w : M) :
    quadraticChar K (Algebra.norm K w) = quadraticChar M w := by
  have : CharP M (ringChar K) := charP_of_injective_algebraMap (algebraMap K M).injective _
  have hM : ringChar M ≠ 2 := by
    rwa [ringChar.eq M (ringChar K)]
  refine MulChar.IsQuadratic.eq_of_eq_coe (quadraticChar_isQuadratic K)
    (quadraticChar_isQuadratic M) hM ?_
  rw [quadraticChar_eq_pow_of_char_ne_two' hM]
  have hn := FiniteField.algebraMap_norm_eq_pow (K := K) (x := w)
  have hc : (Int.cast (quadraticChar K (Algebra.norm K w)) : M) =
      algebraMap K M (Int.cast (quadraticChar K (Algebra.norm K w))) := by simp
  rw [hc, quadraticChar_eq_pow_of_char_ne_two' hK, map_pow, hn, ← pow_mul]
  simp only [Fintype.card_eq_nat_card]
  congr 1
  have hodd : Odd (Nat.card K) := by
    have := FiniteField.odd_card_of_char_ne_two hK
    rw [Fintype.card_eq_nat_card] at this
    exact Nat.odd_iff.mpr this
  have hq : 2 ∣ Nat.card K - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hcardM : Nat.card M = Nat.card K ^ Module.finrank K M := by
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card]
    exact Module.card_eq_pow_finrank
  have hdv : (Nat.card K - 1) ∣ (Nat.card M - 1) := by
    rw [hcardM]
    simpa using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 (Module.finrank K M)
  obtain ⟨c, hc⟩ := hq
  obtain ⟨e, he⟩ := hdv
  have hM2 : Nat.card M / 2 = e * c := by
    have : Nat.card M = 1 + (Nat.card K - 1) * e := by
      have : 0 < Nat.card M := Nat.card_pos
      omega
    rw [this, hc]
    have : (2 * c) * e = 2 * (e * c) := by ring
    omega
  have hK2 : Nat.card K / 2 = c := by omega
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  have hed : (Nat.card M - 1) / (Nat.card K - 1) = e := by
    rw [he]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [hM2, hK2, hed, mul_comm]

end Quadratic

section NormIdentity

open scoped TensorProduct

/-- The relative norm of `a ⊗ 1 - 1 ⊗ x` in `A ⊗ E` is the characteristic polynomial of `x` at `a`
(general finite free algebras; cf. `normLinearPolynomial_eval₂_tensor`). -/
theorem norm_algebraMap_sub_tensor (F E A : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [Module.Free F E] [Module.Finite F E] [CommRing A] [Algebra F A] (x : E) (a : A) :
    Algebra.norm A (algebraMap A (A ⊗[F] E) a - 1 ⊗ₜ[F] x) =
      (Algebra.lmul F E x).charpoly.eval₂ (algebraMap F A) a := by
  rw [← Polynomial.eval_map, ← LinearMap.charpoly_baseChange, Algebra.baseChange_lmul,
    LinearMap.eval_charpoly, Algebra.norm_apply,
    map_sub (Algebra.lmul A (A ⊗[F] E)), AlgHom.commutes]

variable {k M : Type*} [Field k] [Field M] [Algebra k M] [FiniteDimensional k M]

/-- Norm identity: for `x ∈ M`, the `k`-norm of `normLinearPolynomial k M x` modulo `g'` is the
`M / k` norm of `(-1)^d g'(x)`. -/
theorem norm_mk_normLinearPolynomial {g' : k[X]} (hg : g'.Monic) (x : M) :
    Algebra.norm k (AdjoinRoot.mk g' (normLinearPolynomial k M x)) =
      Algebra.norm k ((-1) ^ g'.natDegree * aeval x g') := by
  classical
  let pb := AdjoinRoot.powerBasis' hg
  haveI : Module.Finite k (AdjoinRoot g') := pb.finite
  haveI : Module.Free k (AdjoinRoot g') := hg.free_adjoinRoot
  have hcp : (Algebra.lmul k (AdjoinRoot g') (AdjoinRoot.root g')).charpoly = g' := by
    rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply]
    exact (charpoly_leftMulMatrix pb).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hg)
  have h1 : Algebra.norm k (AdjoinRoot.mk g' (normLinearPolynomial k M x)) =
      Algebra.norm k (algebraMap (AdjoinRoot g') (AdjoinRoot g' ⊗[k] M) (AdjoinRoot.root g') -
        1 ⊗ₜ[k] x) := by
    rw [normLinearPolynomial_mk_tensor k M g' x, Algebra.norm_norm]
  have h2 : Algebra.norm k (algebraMap (AdjoinRoot g') (AdjoinRoot g' ⊗[k] M) (AdjoinRoot.root g') -
        1 ⊗ₜ[k] x) =
      Algebra.norm k (-(algebraMap M (M ⊗[k] AdjoinRoot g') x - 1 ⊗ₜ[k] AdjoinRoot.root g')) := by
    rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.comm k (AdjoinRoot g') M)]
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h3 := norm_algebraMap_sub_tensor k (AdjoinRoot g') M (AdjoinRoot.root g') x
  rw [hcp] at h3
  rw [h1, h2, ← Algebra.norm_norm (S := M), neg_eq_neg_one_mul,
    show (-1 : M ⊗[k] AdjoinRoot g') = algebraMap M _ (-1) by rw [map_neg, map_one],
    map_mul, Algebra.norm_algebraMap, h3]
  have hfr : Module.finrank M (M ⊗[k] AdjoinRoot g') = g'.natDegree := by
    rw [Module.finrank_baseChange, pb.finrank]
    rfl
  rw [hfr, ← Polynomial.aeval_def]

end NormIdentity

section LogDerivative

/-- Power series over `ℂ` with constant term `1` are determined by their logarithmic derivatives. -/
theorem powerSeries_eq_of_X_logDerivative_eq {P Q : PowerSeries ℂ}
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (h : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (PowerSeries.X * (PowerSeries.derivative (R := ℂ)) P * P⁻¹) =
      PowerSeries.coeff n (PowerSeries.X * (PowerSeries.derivative (R := ℂ)) Q * Q⁻¹)) : P = Q := by
  have hlog : PowerSeries.X * (PowerSeries.derivative (R := ℂ)) P * P⁻¹ =
      PowerSeries.X * (PowerSeries.derivative (R := ℂ)) Q * Q⁻¹ := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mul_assoc]
    · exact h n hn
  have hQ0 : Q ≠ 0 := fun h0 => by simp [h0] at hQ
  have hPi : P⁻¹ * P = 1 := PowerSeries.inv_mul_cancel _ (by rw [hP]; exact one_ne_zero)
  have hQi : Q⁻¹ * Q = 1 := PowerSeries.inv_mul_cancel _ (by rw [hQ]; exact one_ne_zero)
  have hX : (PowerSeries.X : PowerSeries ℂ) ≠ 0 := PowerSeries.X_ne_zero
  have h1 : (PowerSeries.derivative (R := ℂ)) P * P⁻¹ = (PowerSeries.derivative (R := ℂ)) Q * Q⁻¹ := by
    apply mul_left_cancel₀ hX
    simpa only [mul_assoc] using hlog
  have hPQ : (PowerSeries.derivative (R := ℂ)) P * Q = (PowerSeries.derivative (R := ℂ)) Q * P := by
    linear_combination (P * Q) * h1 - ((PowerSeries.derivative (R := ℂ)) P * Q) * hPi +
      ((PowerSeries.derivative (R := ℂ)) Q * P) * hQi
  obtain ⟨R, hRQ⟩ : ∃ R, R * Q = P := ⟨P * Q⁻¹, by rw [mul_assoc, hQi, mul_one]⟩
  subst hRQ
  have hDR : Q * Q * (PowerSeries.derivative (R := ℂ)) R = 0 := by
    rw [Derivation.leibniz] at hPQ
    simp only [smul_eq_mul] at hPQ
    linear_combination hPQ
  have hDR0 : (PowerSeries.derivative (R := ℂ)) R = 0 := by
    rcases mul_eq_zero.mp hDR with h0 | h0
    · exact absurd (mul_self_eq_zero.mp h0) hQ0
    · exact h0
  have hR1 : R = 1 := by
    ext n
    cases n with
    | zero =>
      have : PowerSeries.constantCoeff R = 1 := by
        have := hP; rw [map_mul, hQ, mul_one] at this; exact this
      simpa using this
    | succ n =>
      have := congrArg (PowerSeries.coeff n) hDR0
      rw [PowerSeries.coeff_derivative] at this
      simp only [map_zero, mul_eq_zero] at this
      rcases this with h0 | h0
      · simpa using h0
      · exact absurd h0 (by exact_mod_cast Nat.succ_ne_zero n)
  rw [hR1, one_mul]

end LogDerivative

section Character

/-- The complex-valued character `f ↦ quadraticChar K (Algebra.norm K (f mod g))` on `K[X] / (g)`. -/
noncomputable def normQuadraticChar (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : g.Monic) :
    MulChar (AdjoinRoot g) ℂ :=
  haveI : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis' hg).finite
  haveI : Module.Free K (AdjoinRoot g) := hg.free_adjoinRoot
  mulCharNormPullback K (AdjoinRoot g)
    ((quadraticChar K).ringHomComp (Int.castRingHom ℂ))

/-- Unfolding `normQuadraticChar`: it is `quadraticChar K` of the field norm, cast to `ℂ`. -/
theorem normQuadraticChar_apply (K : Type*) [Field K] [Fintype K] {g : K[X]} (hg : g.Monic)
    (f : AdjoinRoot g) :
    normQuadraticChar K hg f = (quadraticChar K (Algebra.norm K f) : ℂ) := rfl

/-- `normQuadraticChar` is nontrivial when `g` is squarefree of positive degree. -/
theorem normQuadraticChar_ne_one {K : Type*} [Field K] [Fintype K] (hK : ringChar K ≠ 2)
    {g : K[X]} (hg : g.Monic) (hsq : Squarefree g) (hd : 0 < g.natDegree) :
    normQuadraticChar K hg ≠ 1 := by
  haveI : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis' hg).finite
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite K
  haveI : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero]; exact_mod_cast hd.ne')
  haveI := adjoinRoot_isReduced_of_squarefree g hsq
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hK
  obtain ⟨u, hu⟩ := finiteReducedAlgebra_unitsMap_norm_surjective K (AdjoinRoot g) a
  intro h
  have h1 := congrArg (fun χ : MulChar (AdjoinRoot g) ℂ => χ (u : AdjoinRoot g)) h
  simp only [normQuadraticChar_apply, MulChar.one_apply (u.isUnit)] at h1
  have : Algebra.norm K (u : AdjoinRoot g) = (a : K) := congrArg Units.val hu
  rw [this, ha] at h1
  norm_num at h1

/-- Pointwise evaluation of `normQuadraticChar` on a norm polynomial. -/
theorem normQuadraticChar_mk_normLinearPolynomial {k M : Type*} [Field k] [Fintype k]
    [Field M] [Fintype M] [Algebra k M] (hk : ringChar k ≠ 2) {g : k[X]} (hg : g.Monic)
    (x : M) :
    normQuadraticChar k hg (AdjoinRoot.mk g (normLinearPolynomial k M x)) =
      (quadraticChar M ((-1) ^ g.natDegree * aeval x g) : ℂ) := by
  haveI : FiniteDimensional k M := Module.Finite.of_finite
  rw [normQuadraticChar_apply, norm_mk_normLinearPolynomial hg, quadraticChar_norm_eq hk]

end Character

section Main

variable {F : Type*} [Field F] [Fintype F] {g : F[X]} {K : Type*} [Field K] [Fintype K]
  [Algebra F K]

/-- A finite-field extension of a field of odd characteristic has odd characteristic. -/
theorem ringChar_ne_two_of_algebra (hF : ringChar F ≠ 2) : ringChar K ≠ 2 := by
  have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
  rwa [ringChar.eq K (ringChar F)]

/-- The two norm characters agree (up to the identification of `M`) on norm polynomials. -/
theorem tsum_normQuadraticChar_extension (hF : ringChar F ≠ 2) (hg : g.Monic)
    (M : Type*) [Field M] [Fintype M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] :
    ∑' x : M, normQuadraticChar K (hg.map (algebraMap F K))
        (AdjoinRoot.mk (g.map (algebraMap F K)) (normLinearPolynomial K M x)) =
      ∑' x : M, normQuadraticChar F hg (AdjoinRoot.mk g (normLinearPolynomial F M x)) := by
  refine tsum_congr fun x => ?_
  rw [normQuadraticChar_mk_normLinearPolynomial (ringChar_ne_two_of_algebra hF) _,
    normQuadraticChar_mk_normLinearPolynomial hF hg, aeval_map_algebraMap,
    hg.natDegree_map]

/-- The power sums of the inverse roots of `L_K` are those of the `n`-th powers of the inverse
roots of `L_F`, for `n = [K : F]`. -/
theorem powerSum_extension (hF : ringChar F ≠ 2) (hg : g.Monic) (hsq : Squarefree g)
    (hd : 0 < g.natDegree) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (hfactor : polynomialDirichletPolynomial g (normQuadraticChar F hg) =
      ∏ i, (1 - Polynomial.C (α i) * X)) {r : ℕ} (β : Fin r → ℂ)
    (hβ : ∀ m : ℕ, 0 < m → (∑ i, β i ^ m) =
      -∑' f : MonicDegree K m, (vonMangoldt f.val : ℂ) *
        normQuadraticChar K (hg.map (algebraMap F K)) (AdjoinRoot.mk (g.map (algebraMap F K)) f.val))
    (m : ℕ) (hm : 0 < m) :
    (∑ i, β i ^ m) = ∑ i, α i ^ (Module.finrank F K * m) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hK2 := ringChar_ne_two_of_algebra (K := K) hF
  have hχF : normQuadraticChar F hg ≠ 1 := normQuadraticChar_ne_one hF hg hsq hd
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  haveI : CharP K (ringChar K) := ringChar.charP K
  let M := FiniteField.Extension K (ringChar K) m
  letI : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype M := Fintype.ofFinite M
  have hfK : Module.finrank K M = m := FiniteField.finrank_extension K (ringChar K) m
  have hfF : Module.finrank F M = Module.finrank F K * m := by
    rw [← Module.finrank_mul_finrank F K M, hfK]
  have h1 := finiteExtension_normLinearPolynomial_dirichlet_trace K M (g.map (algebraMap F K))
    (normQuadraticChar K (hg.map (algebraMap F K)))
  have h2 := finiteExtension_normLinearPolynomial_dirichlet_trace F M g (normQuadraticChar F hg)
  rw [hfK] at h1
  rw [hfF] at h2
  have hα := polynomialDirichlet_power_sum_eq_neg_vonMangoldt_sum hg hχF α hfactor
    (Module.finrank F K * m) (Nat.mul_pos Module.finrank_pos hm)
  rw [hβ m hm, hα, ← h1, ← h2, tsum_normQuadraticChar_extension hF hg M]

/-- Squarefree polynomials over a perfect field stay squarefree after base change to an extension. -/
theorem squarefree_map_algebraMap (hsq : Squarefree g) : Squarefree (g.map (algebraMap F K)) :=
  ((PerfectField.separable_iff_squarefree.mpr hsq).map).squarefree

/-- **Key lemma.** The monic Dirichlet series of `χ_K` is `∏ (1 - α_i ^ n X)`, where `n = [K : F]`
and `L_F(u) = ∏ (1 - α_i u)`. -/
theorem polynomialDirichletSeries_extension (hF : ringChar F ≠ 2) (hg : g.Monic)
    (hsq : Squarefree g) (hd : 0 < g.natDegree) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (hfactor : polynomialDirichletPolynomial g (normQuadraticChar F hg) =
      ∏ i, (1 - Polynomial.C (α i) * X)) :
    polynomialDirichletSeries (g.map (algebraMap F K)) (normQuadraticChar K (hg.map (algebraMap F K))) =
      ∏ i, (1 - PowerSeries.C (α i ^ Module.finrank F K) * PowerSeries.X) := by
  have hgK := hg.map (algebraMap F K)
  have hK2 := ringChar_ne_two_of_algebra (K := K) hF
  have hdK : 0 < (g.map (algebraMap F K)).natDegree := by
    rwa [hg.natDegree_map]
  have hχK := normQuadraticChar_ne_one hK2 hgK (squarefree_map_algebraMap hsq) hdK
  obtain ⟨r, -, β, hβprod, -, hβps⟩ := exists_polynomialDirichlet_root_power_sums hgK hχK
  have hL : polynomialDirichletSeries (g.map (algebraMap F K))
      (normQuadraticChar K hgK) = ∏ i, (1 - PowerSeries.C (β i) * PowerSeries.X) := by
    rw [polynomialDirichletSeries_eq_polynomial hgK hχK, hβprod]
    change Polynomial.coeToPowerSeries.ringHom (∏ i, (1 - Polynomial.C (β i) * X)) = _
    rw [map_prod]
    simp only [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  apply powerSeries_eq_of_X_logDerivative_eq
  · simp
  · simp
  · intro m hm
    rw [powerSeries_coeff_X_logDerivative_of_factorization Finset.univ β _ hL m hm,
      powerSeries_coeff_X_logDerivative_of_factorization Finset.univ
        (fun i => α i ^ Module.finrank F K) _ rfl m hm]
    congr 1
    rw [powerSum_extension hF hg hsq hd α hfactor β hβps m hm]
    exact Finset.sum_congr rfl fun i _ => pow_mul _ _ _

/-- Sum over the monic stratum as a sum over `X ^ t + h`, `deg h < t`. -/
theorem tsum_monicDegree_eq_tsum_degreeLT {R : Type*} [Field R] (t : ℕ) (w : R[X] → ℂ) :
    ∑' f : MonicDegree R t, w f.val = ∑' h : degreeLT R t, w (X ^ t + h.val) :=
  ((monicEquivDegreeLT (R := R) t).symm.tsum_eq (fun f : MonicDegree R t => w f.val)).symm

/-- **Monic interval.** For `K / F` of degree `n`, with `L_F(u) = ∏ (1 - α_i u)`, the sum of
`χ_K(X^t + h)` over `deg h < t` is `(-1)^t e_t(α_1^n, …)`. -/
theorem monicIntervalSum_extension (hF : ringChar F ≠ 2) (hg : g.Monic)
    (hsq : Squarefree g) (hd : 0 < g.natDegree) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (hfactor : polynomialDirichletPolynomial g (normQuadraticChar F hg) =
      ∏ i, (1 - Polynomial.C (α i) * X)) (t : ℕ) :
    ∑' h : degreeLT K t, normQuadraticChar K (hg.map (algebraMap F K))
        (AdjoinRoot.mk (g.map (algebraMap F K)) (X ^ t + h.val)) =
      (-1) ^ t * Multiset.esymm (Finset.univ.val.map fun i => α i ^ Module.finrank F K) t := by
  have h1 := polynomialDirichletSeries_extension (K := K) hF hg hsq hd α hfactor
  have h2 := congrArg (PowerSeries.coeff t) h1
  rw [coeff_polynomialDirichletSeries, tsum_monicDegree_eq_tsum_degreeLT t
    (fun f => normQuadraticChar K (hg.map (algebraMap F K)) (AdjoinRoot.mk _ f))] at h2
  rw [h2]
  have h3 : (∏ i, (1 - PowerSeries.C (α i ^ Module.finrank F K) * PowerSeries.X) :
      PowerSeries ℂ) = ((∏ i, (1 - Polynomial.C (α i ^ Module.finrank F K) * X) : ℂ[X]) :
        PowerSeries ℂ) := by
    symm
    change Polynomial.coeToPowerSeries.ringHom (∏ i, (1 - Polynomial.C (α i ^ Module.finrank F K) * X)) = _
    rw [map_prod]
    simp only [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [h3, Polynomial.coeff_coe]
  have := Multiset.coeff_prod_one_sub_C_mul_X (Finset.univ.val.map fun i => α i ^ Module.finrank F K) t
  rw [Multiset.map_map] at this
  exact this

end Main

section Central

variable {K : Type*} [Field K] [Fintype K]

/-- The parametrization `(j, λ, f) ↦ λ f` of the nonzero polynomials of degree `< t`. -/
noncomputable def centralParam (K : Type*) [Field K] (t : ℕ)
    (s : Σ j : Fin t, Kˣ × MonicDegree K j.val) : degreeLT K t :=
  ⟨C (s.2.1 : K) * s.2.2.val, by
    rw [mem_degreeLT, degree_C_mul s.2.1.ne_zero, degree_eq_natDegree s.2.2.2.1.ne_zero,
      s.2.2.2.2]
    exact_mod_cast s.1.2⟩

theorem leadingCoeff_C_mul_monic' (a : Kˣ) {f : K[X]} (hf : f.Monic) :
    (C (a : K) * f).leadingCoeff = a := by
  rw [leadingCoeff_mul, leadingCoeff_C, hf.leadingCoeff, mul_one]

/-- The parametrization `centralParam` of nonzero polynomials of degree `< t` is injective. -/
theorem centralParam_injective (t : ℕ) : Function.Injective (centralParam K t) := by
  rintro ⟨j, a, f⟩ ⟨j', b, f'⟩ h
  have h' : C (a : K) * f.val = C (b : K) * f'.val := congrArg Subtype.val h
  have hl := congrArg leadingCoeff h'
  rw [leadingCoeff_C_mul_monic' a f.2.1, leadingCoeff_C_mul_monic' b f'.2.1] at hl
  have hd := congrArg natDegree h'
  rw [natDegree_C_mul a.ne_zero, natDegree_C_mul b.ne_zero, f.2.2, f'.2.2] at hd
  have hj : j = j' := Fin.ext hd
  subst hj
  have hab : a = b := Units.ext hl
  subst hab
  have : f.val = f'.val := mul_left_cancel₀ (by simpa using a.ne_zero) h'
  rw [Subtype.ext this]

/-- Every nonzero polynomial of degree `< t` is in the range of `centralParam`. -/
theorem mem_range_centralParam (t : ℕ) (h : degreeLT K t) (h0 : h ≠ 0) :
    h ∈ Set.range (centralParam K t) := by
  have hne : h.val ≠ 0 := fun h0' => h0 (Subtype.ext h0')
  have hlt : h.val.natDegree < t := by
    have := mem_degreeLT.1 h.2
    exact (natDegree_lt_iff_degree_lt hne).2 this
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, (u : K) = h.val.leadingCoeff :=
    ⟨(isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 hne)).unit, rfl⟩
  have hmonic : (C (↑u⁻¹ : K) * h.val).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu]
    exact u.inv_mul
  refine ⟨⟨⟨h.val.natDegree, hlt⟩, u, ⟨C (↑u⁻¹ : K) * h.val, hmonic,
    natDegree_C_mul u⁻¹.ne_zero⟩⟩, ?_⟩
  apply Subtype.ext
  change C (u : K) * (C (↑u⁻¹ : K) * h.val) = h.val
  rw [← mul_assoc, ← C_mul, u.mul_inv, C_1, one_mul]

/-- **Central interval.** The sum of a multiplicative character over `deg h < t` is the sum over
scalars times the sum of the monic sums of degree `< t`. -/
theorem centralIntervalSum {g : K[X]} (hg : g.Monic) (hd : 0 < g.natDegree) (t : ℕ) :
    ∑' h : degreeLT K t, normQuadraticChar K hg (AdjoinRoot.mk g h.val) =
      (∑ a : Kˣ, normQuadraticChar K hg (AdjoinRoot.mk g (C (a : K)))) *
        ∑ j ∈ Finset.range t, ∑' f : MonicDegree K j,
          normQuadraticChar K hg (AdjoinRoot.mk g f.val) := by
  haveI : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero]; exact_mod_cast hd.ne')
  set ψ := normQuadraticChar K hg with hψ
  haveI : ∀ j : ℕ, Finite (MonicDegree K j) := fun j => finiteMonicNatDegree j
  haveI : Finite (degreeLT K t) := Finite.of_equiv (Fin t → K) (degreeLTEquiv K t).toEquiv.symm
  have hsupp : Function.support (fun h : degreeLT K t => ψ (AdjoinRoot.mk g h.val)) ⊆
      Set.range (centralParam K t) := by
    intro h hh
    apply mem_range_centralParam
    rintro rfl
    apply hh
    simp only [ZeroMemClass.coe_zero, map_zero]
    exact MulChar.map_zero ψ
  rw [← (centralParam_injective t).tsum_eq hsupp]
  have hmul : ∀ s : Σ j : Fin t, Kˣ × MonicDegree K j.val,
      ψ (AdjoinRoot.mk g (centralParam K t s).val) =
        ψ (AdjoinRoot.mk g (C (s.2.1 : K))) * ψ (AdjoinRoot.mk g s.2.2.val) := by
    intro s
    change ψ (AdjoinRoot.mk g (C (s.2.1 : K) * s.2.2.val)) = _
    rw [map_mul, map_mul]
  simp only [hmul]
  rw [Summable.tsum_sigma' (fun _ => Summable.of_finite) Summable.of_finite]
  simp only [Summable.tsum_prod' Summable.of_finite (fun _ => Summable.of_finite)]
  simp only [tsum_mul_left, tsum_mul_right]
  rw [tsum_fintype, tsum_fintype]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => ∑' f : MonicDegree K j,
    ψ (AdjoinRoot.mk g f.val)) t

/-- On a constant `a`, `normQuadraticChar` equals `quadraticChar K a ^ deg g`. -/
theorem normQuadraticChar_mk_C {g : K[X]} (hg : g.Monic) (a : K) :
    normQuadraticChar K hg (AdjoinRoot.mk g (C a)) = (quadraticChar K a : ℂ) ^ g.natDegree := by
  haveI : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis' hg).finite
  haveI : Module.Free K (AdjoinRoot g) := hg.free_adjoinRoot
  have hfr : Module.finrank K (AdjoinRoot g) = g.natDegree := by
    rw [(AdjoinRoot.powerBasis' hg).finrank]; rfl
  have h : AdjoinRoot.mk g (C a) = algebraMap K (AdjoinRoot g) a := rfl
  rw [normQuadraticChar_apply, h, Algebra.norm_algebraMap, hfr, map_pow]
  push_cast
  rfl

/-- The sum of `χ_K` over the scalars `Kˣ`: `|K| - 1` if `deg g` is even and `0` if odd. -/
theorem sum_units_normQuadraticChar_C (hK : ringChar K ≠ 2) {g : K[X]} (hg : g.Monic) :
    ∑ a : Kˣ, normQuadraticChar K hg (AdjoinRoot.mk g (C (a : K))) =
      if Even g.natDegree then (Fintype.card K : ℂ) - 1 else 0 := by
  simp only [normQuadraticChar_mk_C]
  split_ifs with he
  · have h1 : ∀ a : Kˣ, (quadraticChar K (a : K) : ℂ) ^ g.natDegree = 1 := by
      intro a
      obtain ⟨m, hm⟩ := he
      have := quadraticChar_sq_one (a.ne_zero)
      rw [hm, ← two_mul, pow_mul]
      have h2 : (quadraticChar K (a : K) : ℂ) ^ 2 = 1 := by exact_mod_cast this
      rw [h2, one_pow]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul, mul_one]
    have : 1 ≤ Fintype.card K := Fintype.card_pos
    push_cast [this]
    ring
  · have h1 : ∀ a : Kˣ, (quadraticChar K (a : K) : ℂ) ^ g.natDegree = quadraticChar K (a : K) := by
      intro a
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
      have h2 : (quadraticChar K (a : K) : ℂ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one a.ne_zero
      rw [hm, pow_succ, pow_mul, h2, one_pow, one_mul]
    simp only [h1]
    have h0 := quadraticChar_sum_zero hK
    have h3 : ∑ a : Kˣ, (quadraticChar K (a : K) : ℤ) = ∑ a : K, quadraticChar K a := by
      have := (Units.val_injective (α := K)).tsum_eq (f := fun a : K => quadraticChar K a)
        (by intro a ha; exact ⟨Units.mk0 a (by rintro rfl; simp at ha), rfl⟩)
      rw [tsum_fintype, tsum_fintype] at this
      exact this
    rw [← Int.cast_sum, h3, h0]
    simp

end Central

section CentralExtension

variable {F : Type*} [Field F] [Fintype F] {g : F[X]} {K : Type*} [Field K] [Fintype K]
  [Algebra F K]

/-- **Central interval over `K / F`.** For `L_F(u) = ∏ (1 - α_i u)` and `n = [K : F]`,
`∑_{deg h < t} χ_K(h) = (|K| - 1) ∑_{j<t} (-1)^j e_j(α^n)` if `deg g` is even, and `0` if odd. -/
theorem centralIntervalSum_extension (hF : ringChar F ≠ 2) (hg : g.Monic)
    (hsq : Squarefree g) (hd : 0 < g.natDegree) {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (hfactor : polynomialDirichletPolynomial g (normQuadraticChar F hg) =
      ∏ i, (1 - Polynomial.C (α i) * X)) (t : ℕ) :
    ∑' h : degreeLT K t, normQuadraticChar K (hg.map (algebraMap F K))
        (AdjoinRoot.mk (g.map (algebraMap F K)) h.val) =
      (if Even g.natDegree then (Fintype.card K : ℂ) - 1 else 0) *
        ∑ j ∈ Finset.range t, (-1) ^ j *
          Multiset.esymm (Finset.univ.val.map fun i => α i ^ Module.finrank F K) j := by
  have hgK := hg.map (algebraMap F K)
  have hdK : 0 < (g.map (algebraMap F K)).natDegree := by rwa [hg.natDegree_map]
  rw [centralIntervalSum hgK hdK, sum_units_normQuadraticChar_C
    (ringChar_ne_two_of_algebra (K := K) hF), hg.natDegree_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_monicDegree_eq_tsum_degreeLT j
    (fun f => normQuadraticChar K hgK (AdjoinRoot.mk (g.map (algebraMap F K)) f))]
  exact monicIntervalSum_extension hF hg hsq hd α hfactor j

/-- The L-polynomial of `χ_F` factors as `∏ (1 - α_i u)` (so the results above apply). -/
theorem exists_inverseRoots_normQuadraticChar (hF : ringChar F ≠ 2) (hg : g.Monic)
    (hsq : Squarefree g) (hd : 0 < g.natDegree) :
    ∃ (r : ℕ) (α : Fin r → ℂ), polynomialDirichletPolynomial g (normQuadraticChar F hg) =
      ∏ i, (1 - Polynomial.C (α i) * X) := by
  obtain ⟨r, -, α, h, -⟩ := exists_polynomialDirichlet_root_power_sums hg
    (normQuadraticChar_ne_one hF hg hsq hd)
  exact ⟨r, α, h⟩

end CentralExtension

end ChowlaAndTwinPrimeOverFqT
