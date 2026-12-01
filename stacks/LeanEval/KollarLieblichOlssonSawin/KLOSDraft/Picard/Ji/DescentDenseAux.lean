module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs

set_option maxSynthPendingDepth 3

/-!
# Density transfer along a field extension (pure algebra)

If `S ⊆ V₀` is `k₀`-dense and `ι : V₀ → V` is semilinear along `k₀ ⊆ k`, sending a `k₀`-basis of
`V₀` to a `k`-basis of `V`, then `ι '' S` is `k`-dense.  Proof: transport the polynomial to the
basis `b`, apply a `k₀`-linear functional `k → k₀` nonvanishing on one coefficient to the
coefficients, and use density of `S`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.Ji

section
variable {k₀ k V₀ V : Type*} [Field k₀] [Field k] [Algebra k₀ k] [AddCommGroup V₀]
  [Module k₀ V₀] [AddCommGroup V] [Module k V]

theorem isDenseSet_baseChange_aux {n : ℕ} (b₀ : Module.Basis (Fin n) k₀ V₀)
    (b : Module.Basis (Fin n) k V) (ι : V₀ →ₛₗ[algebraMap k₀ k] V) (hb : ∀ i, ι (b₀ i) = b i)
    {S : Set V₀} (hS : KLOS.IsDenseSet (k := k₀) S) : KLOS.IsDenseSet (k := k) (ι '' S) := by
  intro n' b' P hP
  have hn : n' = n := by
    simpa using Fintype.card_congr (b'.indexEquiv b)
  subst hn
  classical
  set M : Matrix (Fin n') (Fin n') k := fun j i => b'.repr (b i) j with hM
  set N : Matrix (Fin n') (Fin n') k := fun i l => b.repr (b' l) i with hN
  have hMN : M * N = 1 := by
    ext j l
    have h1 : b' l = ∑ i, b.repr (b' l) i • b i := (b.sum_repr (b' l)).symm
    have h2 := congrArg (fun v => b'.repr v j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hM, hN]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
    rw [← h2]
    by_cases h : l = j
    · subst h; simp
    · simp [h, Ne.symm h]
  let σ : Fin n' → MvPolynomial (Fin n') k := fun j => ∑ i, C (M j i) * X i
  let τ : Fin n' → MvPolynomial (Fin n') k := fun i => ∑ l, C (N i l) * X l
  have hστ : ∀ j, bind₁ τ (σ j) = X j := by
    intro j
    simp only [σ, τ, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have : ∀ l, ∑ i, M j i * N i l = (1 : Matrix _ _ k) j l := fun l => by
      rw [← hMN, Matrix.mul_apply]
    simp_rw [this, Matrix.one_apply]
    simp [apply_ite C, Finset.sum_ite_eq]
  set Q := bind₁ σ P with hQ
  have hQne : Q ≠ 0 := by
    intro h0
    apply hP
    have : bind₁ τ Q = P := by
      rw [hQ, bind₁_bind₁]
      simp_rw [hστ]
      exact AlgHom.congr_fun bind₁_X_left P
    rw [← this, h0, map_zero]
  obtain ⟨m, hm⟩ : ∃ m, Q.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hQne (MvPolynomial.ext _ _ (fun m => by simpa using h m))
  obtain ⟨lam, hlam⟩ : ∃ lam : k →ₗ[k₀] k₀, lam (Q.coeff m) ≠ 0 := by
    by_contra h
    push Not at h
    exact hm ((Module.forall_dual_apply_eq_zero_iff k₀ (Q.coeff m)).1 h)
  let Q' : MvPolynomial (Fin n') k₀ := ∑ d ∈ Q.support, monomial d (lam (Q.coeff d))
  have hQ'ne : Q' ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff m) h0
    simp only [Q', coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    by_cases hmem : m ∈ Q.support
    · simp [hmem] at this; exact hlam this
    · exact hm (by simpa using hmem)
  obtain ⟨s, hs, hsne⟩ := hS n' b₀ Q' hQ'ne
  refine ⟨ι s, ⟨s, hs, rfl⟩, ?_⟩
  set c : Fin n' → k₀ := fun i => b₀.repr s i with hc
  have hvec : (fun j => b'.repr (ι s) j) = fun j => eval (fun i => algebraMap k₀ k (c i)) (σ j) := by
    funext j
    have h1 : s = ∑ i, c i • b₀ i := (b₀.sum_repr s).symm
    have h2 : ι s = ∑ i, algebraMap k₀ k (c i) • b i := by
      conv_lhs => rw [h1]
      simp [map_sum, hb]
    rw [h2]
    simp only [σ, hM, map_sum, map_mul, eval_C, eval_X, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm, Algebra.smul_def]
    
  have hev : eval (fun j => b'.repr (ι s) j) P = eval (fun i => algebraMap k₀ k (c i)) Q := by
    rw [hvec, hQ]
    exact (eval₂Hom_bind₁ _ _ _ _).symm
  rw [hev]
  intro h0
  apply hsne
  have hlin : lam (eval (fun i => algebraMap k₀ k (c i)) Q) = eval c Q' := by
    rw [eval_eq', map_sum]
    simp only [Q', map_sum, eval_monomial]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have : ∏ i, algebraMap k₀ k (c i) ^ d i = algebraMap k₀ k (∏ i, c i ^ d i) := by
      simp [map_prod]
    rw [this, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, Finsupp.prod_fintype _ _ (by simp)]
    ring
  have : lam (eval (fun i => algebraMap k₀ k (c i)) Q) = 0 := by rw [h0, map_zero]
  rw [hlin] at this
  exact this

end
end KLOS.Ji
end
