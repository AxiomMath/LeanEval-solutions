module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ExpPoly
public import LeanEval.DirichletWeyl.Weil.LinearAlgebra.Charpoly.PointCountPositivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Euler characteristic from point counts over all `𝔽_{p^n}` (BLUEPRINT-CS.md, §3(d1), nodes E1/E2)

Abstract form: if `Σ_i (-1)^i Tr(F_i^n)` (images in `ℂ`) equals an exponential polynomial `Σ_k c_k
a_k^n` with all `a_k ≠ 0` for every `n ≥ 1`, where the `F_i` are automorphisms of finite-dimensional
spaces `V_i`, then
`Σ_i (-1)^i dim V_i = Σ_k c_k`.

The trace/roots identity `LinearMap.map_trace_pow_eq_sum_roots_charpoly_map_pow` is from the `Weil`
library (AxiomMath/Weil, `Weil.LinearAlgebra.Charpoly.PointCountPositivity`); uniqueness of
exponential polynomials is
`DirichletWeylBound.CharSum.expPoly_coeff_eq`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Polynomial

section Aux

theorem multiset_sum_map_eq_sum_count (R : Multiset ℂ) (f : ℂ → ℂ) (T : Finset ℂ)
    (hT : ∀ x ∈ R, x ∈ T) :
    (R.map f).sum = ∑ x ∈ T, (R.count x : ℂ) * f x := by
  classical
  rw [Finset.sum_multiset_map_count]
  rw [← Finset.sum_subset (s₁ := R.toFinset) (s₂ := T)]
  · simp [nsmul_eq_mul]
  · intro x hx; exact hT x (Multiset.mem_toFinset.1 hx)
  · intro x _ hx
    simp [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]

theorem sum_count_eq_card' (R : Multiset ℂ) (T : Finset ℂ) (hT : ∀ x ∈ R, x ∈ T) :
    ∑ x ∈ T, (R.count x : ℂ) = R.card := by
  simpa using multiset_sum_map_eq_sum_count R (fun _ => 1) T hT |>.symm.trans (by simp)

end Aux

/-- The alternating trace sequence of automorphisms is an exponential polynomial with nonzero bases
(the nonzero roots of the characteristic polynomials), whose total weight is the alternating
dimension. -/
theorem exists_expPoly_of_traces {E : Type*} [Field E] (ι : E →+* ℂ) (s : Finset ℤ)
    (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
    [∀ i, FiniteDimensional E (V i)] (F : ∀ i, V i ≃ₗ[E] V i)
    (T0 : Finset ℂ) (hT0' : ∀ x ∈ T0, x ≠ 0) :
    ∃ (T : Finset ℂ) (m : ℂ → ℂ), T0 ⊆ T ∧ (∀ x ∈ T, x ≠ 0) ∧
      (∀ n : ℕ,
        ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) =
          ∑ x ∈ T, m x * x ^ n) ∧
      ∑ x ∈ T, m x = ∑ i ∈ s, (-1 : ℂ) ^ i * (Module.finrank E (V i) : ℂ) ∧
      ∀ x, ∃ z : ℤ, m x = z := by
  classical
  set R : ℤ → Multiset ℂ := fun i => (((F i : V i →ₗ[E] V i).charpoly).map ι).roots with hR
  have hι : Function.Injective ι := ι.injective
  have hR0 : ∀ i x, x ∈ R i → x ≠ 0 := by
    intro i x hx hx0
    subst hx0
    have hne : ((F i : V i →ₗ[E] V i).charpoly.map ι) ≠ 0 :=
      ((F i : V i →ₗ[E] V i).charpoly_monic.map ι).ne_zero
    have hroot := (mem_roots hne).1 hx
    have h1 : (F i : V i →ₗ[E] V i).charpoly.IsRoot 0 := by
      rw [IsRoot, ← coeff_zero_eq_eval_zero]
      have := hroot
      rw [IsRoot, eval_map, eval₂_at_zero] at this
      exact hι (by simpa using this)
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2
        h1).exists_hasEigenvector
    have h2 := hv.apply_eq_smul
    rw [zero_smul] at h2
    exact hv.2 ((F i).injective (by simpa using h2))
  set T : Finset ℂ := T0 ∪ s.biUnion (fun i => (R i).toFinset) with hT
  have hTa : T0 ⊆ T := fun k hk => by simp [hT, hk]
  have hTR : ∀ i ∈ s, ∀ x ∈ R i, x ∈ T := fun i hi x hx => by
    simp only [hT, Finset.mem_union, Finset.mem_biUnion]; exact Or.inr ⟨i, hi, by simpa using hx⟩
  have hT0 : ∀ x ∈ T, x ≠ 0 := by
    intro x hx
    simp only [hT, Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset] at hx
    rcases hx with hx | ⟨i, _, hi⟩
    · exact hT0' x hx
    · exact hR0 i x hi
  set m : ℂ → ℂ := fun x => ∑ i ∈ s, (-1 : ℂ) ^ i * ((R i).count x : ℂ) with hm
  have hn : ∀ n : ℕ,
        ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) =
          ∑ x ∈ T, m x * x ^ n := by
    intro n
    rw [map_sum]
    simp only [hm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_zpow₀, map_neg, map_one,
      LinearMap.map_trace_pow_eq_sum_roots_charpoly_map_pow,
      multiset_sum_map_eq_sum_count _ _ T (hTR i hi), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  refine ⟨T, m, hTa, hT0, hn, ?_, fun x => ?_⟩
  swap
  · refine ⟨∑ i ∈ s, (if Even i then 1 else -1) * ((R i).count x : ℤ), ?_⟩
    simp only [hm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.even_or_odd i with h | h
    · simp [h, h.neg_one_zpow]
    · simp [h.neg_one_zpow, Int.not_even_iff_odd.2 h]
  simp only [hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, sum_count_eq_card' _ T (hTR i hi), hR,
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective hι,
    LinearMap.charpoly_natDegree]


/-- **Euler characteristic from point counts (abstract form).** If `Σ_i (-1)^i Tr(F_i^n) = Σ_k c_k
a_k^n` (in `ℂ` via `ι`) for all `n ≥ 1`, with all `a_k ≠ 0` and all `F_i` automorphisms, then
`Σ_i (-1)^i dim V_i = Σ_k c_k`. -/
theorem alternating_finrank_eq_sum_coeff {E : Type*} [Field E] (ι : E →+* ℂ) (s : Finset ℤ)
    (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
    [∀ i, FiniteDimensional E (V i)] (F : ∀ i, V i ≃ₗ[E] V i)
    {κ : Type*} [Fintype κ] (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n →
      ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) =
        ∑ k, c k * a k ^ n) :
    ∑ i ∈ s, (-1 : ℂ) ^ i * (Module.finrank E (V i) : ℂ) = ∑ k, c k := by
  classical
  obtain ⟨T, m, hTa, hT0, hn, hsum, -⟩ := exists_expPoly_of_traces ι s V F
    (Finset.univ.image a) (by simpa using fun k => ha k)
  have hco := fun lam (hl : lam ≠ 0) =>
    expPoly_coeff_eq (fun x : T => m x) (fun x : T => (x : ℂ)) c a
      (fun n hn' => by
        rw [Finset.sum_coe_sort T (fun x => m x * x ^ n), ← hn n]; exact h n hn') lam hl
  have h1 : ∀ lam ∈ T, m lam = ∑ k ∈ Finset.univ.filter (fun k => a k = lam), c k := by
    intro lam hl
    rw [← hco lam (hT0 lam hl)]
    have : Finset.univ.filter (fun x : T => (x : ℂ) = lam) = {⟨lam, hl⟩} := by
      ext x; simp [Subtype.ext_iff]
    rw [this]; simp
  rw [← hsum, Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun k _ => hTa (by simp)) c

/-- **E2.** Two such data with the same trace sequences have the same alternating dimension. -/
theorem alternating_finrank_eq_of_traces_eq {E E' : Type*} [Field E] [Field E']
    (ι : E →+* ℂ) (ι' : E' →+* ℂ) (s s' : Finset ℤ)
    (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
    [∀ i, FiniteDimensional E (V i)] (F : ∀ i, V i ≃ₗ[E] V i)
    (V' : ℤ → Type*) [∀ i, AddCommGroup (V' i)] [∀ i, Module E' (V' i)]
    [∀ i, FiniteDimensional E' (V' i)] (F' : ∀ i, V' i ≃ₗ[E'] V' i)
    (h : ∀ n : ℕ, 1 ≤ n →
      ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) =
        ι' (∑ i ∈ s', (-1 : E') ^ i * LinearMap.trace E' (V' i) (((F' i : V' i →ₗ[E'] V' i)) ^ n)))
            :
    ∑ i ∈ s, (-1 : ℂ) ^ i * (Module.finrank E (V i) : ℂ) =
      ∑ i ∈ s', (-1 : ℂ) ^ i * (Module.finrank E' (V' i) : ℂ) := by
  obtain ⟨T, m, -, hT0, hn, hsum, -⟩ := exists_expPoly_of_traces ι' s' V' F' ∅ (by simp)
  rw [← hsum]
  exact alternating_finrank_eq_sum_coeff ι s V F (κ := T) (fun x => m x) (fun x => (x : ℂ))
    (fun x => hT0 x x.2) (fun n hn' => by
      rw [h n hn', hn n, Finset.sum_coe_sort T (fun x => m x * x ^ n)]) |>.trans
    (Finset.sum_coe_sort T m)

/-- **E1.** Constant sheaf on `X' = {r(r-1)w(w-1)(rw-1) ≠ 0}`: if the point counts over `𝔽_{q^n}`
are
`(q^n-2)(q^n-3) = q^{2n} - 5 q^n + 6`, the Euler characteristic is `1 - 5 + 6 = 2`. -/
theorem alternating_finrank_arrangement {E : Type*} [Field E] (ι : E →+* ℂ) (s : Finset ℤ)
    (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
    [∀ i, FiniteDimensional E (V i)] (F : ∀ i, V i ≃ₗ[E] V i)
    (q : ℂ) (hq : q ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n →
      ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) =
        (q ^ 2) ^ n - 5 * q ^ n + 6 * 1 ^ n) :
    ∑ i ∈ s, (-1 : ℂ) ^ i * (Module.finrank E (V i) : ℂ) = 2 := by
  have := alternating_finrank_eq_sum_coeff ι s V F (κ := Fin 3) ![1, -5, 6] ![q ^ 2, q, 1]
    (by intro k; fin_cases k <;> simp [hq]) (fun n hn => by
      rw [h n hn]; simp [Fin.sum_univ_succ]; ring)
  rw [this]; simp [Fin.sum_univ_succ]; norm_num

end DirichletWeylBound.CharSum
