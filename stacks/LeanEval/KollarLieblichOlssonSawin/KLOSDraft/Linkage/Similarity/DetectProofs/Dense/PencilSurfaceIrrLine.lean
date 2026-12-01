module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(B): a general line through a point `σ` misses a codimension-`≥ 2` locus `R`

Pure algebra.  Let `R ⊆ K'^J` have `CodimGE2` (its Zariski closure has dimension `≤ #J − 2`; `K'/k`
a field extension).  Then for every `σ ∈ k^J` there is a nonzero polynomial `P ∈ k[J]` such that for
every `τ ∈ k^J` with `P(τ) ≠ 0`, neither `τ` nor any `σ + uτ` (`u ∈ K'`, `u ≠ 0`) lies in `R`.

Proof.  For a prime `P ⊇ I` of `K'[x]`, write `Q = K'[x]/P` (a domain with `trdeg Q ≤ #J − 2`).
The algebra maps `K'[τ] → Q`, `τ_i ↦ x̄_i` and `K'[τ] → Q[t]`, `τ_i ↦ t (x̄_i − σ_i)` cannot be
injective for transcendence degree reasons (`trdeg Q[t] = trdeg Q + 1 < #J`), so they have nonzero
kernel elements `F_P`, `G_P`.  If `c = τ ∈ R` (resp. `c = σ + uτ ∈ R`) then `P ⊆ 𝔪_c` for a minimal
prime `P` over `I`, and `F_P(τ) = 0` (resp. `G_P(τ) = 0`, specialising `t = u⁻¹`).  Let `H` be the
product over the finitely many minimal primes.  Finally `H ∈ K'[J]` is descended to a nonzero
`P ∈ k[J]` by applying a `k`-linear functional `K' → k` to the coefficients.
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

theorem descent_aux {k K' : Type*} [Field k] [Field K'] [Algebra k K'] {J : Type} [Fintype J]
    (H : MvPolynomial J K') (hH : H ≠ 0) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧ ∀ τ : J → k, eval τ P ≠ 0 →
      eval (fun i => algebraMap k K' (τ i)) H ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, H.coeff d ≠ 0 := by
    by_contra h; push Not at h; exact hH (MvPolynomial.ext _ _ (by simpa using h))
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual k K', l (H.coeff d) ≠ 0 := by
    by_contra h; push Not at h
    exact hd ((Module.forall_dual_apply_eq_zero_iff k (H.coeff d)).mp h)
  refine ⟨∑ m ∈ H.support, monomial m (l (H.coeff m)), ?_, fun τ hτ hH0 => hτ ?_⟩
  · intro h0
    have h2 := congrArg ((fun p : MvPolynomial _ _ => p.coeff d)) h0
    rw [coeff_sum] at h2
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, hd, not_false_eq_true,
      if_true, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    exact hl h2
  · have h1 : l (eval (fun i => algebraMap k K' (τ i)) H) = 0 := by rw [hH0]; simp
    rw [eval_eq'] at h1
    rw [map_sum] at h1
    simp only [eval_sum, eval_monomial]
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : H.coeff m * ∏ i, algebraMap k K' (τ i) ^ m i = (∏ i, τ i ^ m i) • H.coeff m := by
      rw [Algebra.smul_def, mul_comm]; simp [map_prod]
    rw [this, map_smul, smul_eq_mul, mul_comm]

theorem ker_ne_bot_of_trdeg {K' : Type u} [Field K'] {J : Type} [Fintype J]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra K' B]
    (ψ : MvPolynomial J K' →ₐ[K'] B) (t : Cardinal.{u}) (hB : Algebra.trdeg K' B ≤ t)
    (ht : t < (Fintype.card J : Cardinal)) : ∃ G : MvPolynomial J K', G ≠ 0 ∧ ψ G = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro G hG; by_contra h; exact hcon G h hG
  have h1 := trdeg_le_of_injective ψ hinj
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  simp at h1
  have h3 : (Fintype.card J : Cardinal) ≤ t := h1.trans hB
  exact h3.not_gt ht

theorem cardlem {a : Cardinal.{u}} {n : ℕ} (h : a + 2 ≤ n) : a + 1 < n ∧ a < n := by
  have ha : a < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans h) (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp ha
  have h' : m + 2 ≤ n := by exact_mod_cast h
  constructor <;> (norm_cast; try omega)

theorem trdeg_polynomial_quot {K' : Type u} [Field K'] {J : Type}
    (P : Ideal (MvPolynomial J K')) [hP : P.IsPrime] :
    Algebra.trdeg K' (Polynomial (MvPolynomial J K' ⧸ P)) =
      Algebra.trdeg K' (MvPolynomial J K' ⧸ P) + 1 := by
  haveI : FaithfulSMul K' (MvPolynomial J K' ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective K' _).mpr (algebraMap K' _).injective
  have h := trdeg_add_eq K' (MvPolynomial J K' ⧸ P) (A := Polynomial (MvPolynomial J K' ⧸ P))
  rw [Polynomial.trdeg_of_isDomain] at h
  exact h.symm

/-- Nonzero element of `P` (`P` prime, small quotient). -/
theorem exists_ne_zero_mem {K' : Type u} [Field K'] {J : Type} [Fintype J]
    (P : Ideal (MvPolynomial J K')) [hP : P.IsPrime]
    (h : Algebra.trdeg K' (MvPolynomial J K' ⧸ P) + 2 ≤ (Fintype.card J : Cardinal)) :
    ∃ G : MvPolynomial J K', G ≠ 0 ∧ G ∈ P := by
  obtain ⟨G, hG, hG0⟩ := ker_ne_bot_of_trdeg (Ideal.Quotient.mkₐ K' P)
    (Algebra.trdeg K' (MvPolynomial J K' ⧸ P)) le_rfl (by
      have := (cardlem h).2; exact this)
  exact ⟨G, hG, by simpa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using hG0⟩

/-- The projected-line relation: nonzero polynomial `G` with `G((x − σ)/u) = 0` on `V(P)`. -/
theorem exists_line_relation {K' : Type u} [Field K'] {J : Type} [Fintype J]
    (P : Ideal (MvPolynomial J K')) [hP : P.IsPrime]
    (h : Algebra.trdeg K' (MvPolynomial J K' ⧸ P) + 2 ≤ (Fintype.card J : Cardinal))
    (σ : J → K') :
    ∃ G : MvPolynomial J K', G ≠ 0 ∧ ∀ (c : J → K'), (∀ p ∈ P, eval c p = 0) → ∀ u : K', u ≠ 0 →
      eval (fun i => (c i - σ i) / u) G = 0 := by
  let Q := MvPolynomial J K' ⧸ P
  let ψ : MvPolynomial J K' →ₐ[K'] Polynomial Q :=
    MvPolynomial.aeval fun i => Polynomial.C (Ideal.Quotient.mk P (X i) - algebraMap K' Q (σ i)) *
      Polynomial.X
  obtain ⟨G, hG, hG0⟩ := ker_ne_bot_of_trdeg ψ (Algebra.trdeg K' Q + 1)
    (by rw [trdeg_polynomial_quot]) (by have := (cardlem h).1; exact this)
  refine ⟨G, hG, fun c hc u hu => ?_⟩
  have hker : P ≤ RingHom.ker (MvPolynomial.aeval (R := K') c).toRingHom := by
    intro p hp; simpa using hc p hp
  let e : Q →ₐ[K'] K' := Ideal.Quotient.liftₐ P (MvPolynomial.aeval c) (fun p hp => by simpa using hc p hp)
  let ev : Polynomial Q →+* K' := Polynomial.eval₂RingHom e.toRingHom u⁻¹
  have hcomp : (ev.comp ψ.toRingHom) =
      (MvPolynomial.eval₂Hom (RingHom.id K') (fun i => (c i - σ i) / u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ev, ψ, e]
    · intro i
      have he : e (Ideal.Quotient.mk P (MvPolynomial.X i)) = c i := by
        show (MvPolynomial.aeval c) (MvPolynomial.X i) = c i
        simp
      simp only [ev, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_sub, AlgHom.coe_toRingHom, he,
        MvPolynomial.eval₂Hom_X', div_eq_mul_inv]
      simp [e] at he ⊢
      first | (left; exact he) | (right; exact he) | ring
  have := congrArg (fun F => F G) hcomp
  simp only [RingHom.comp_apply] at this
  have h0 : ψ.toRingHom G = 0 := hG0
  rw [h0, map_zero] at this
  simpa [MvPolynomial.coe_eval₂Hom] using this.symm

/-- **Leaf C(B).**  A general line through a `k`-point `σ` misses a locus of codimension `≥ 2`:
neither `τ` nor any `σ + uτ`, `u ∈ K'^×`, lies in `R`, as soon as `P(τ) ≠ 0`. -/
theorem exists_poly_line_misses {k K' : Type u} [Field k] [Field K'] [Algebra k K'] {J : Type}
    [Fintype J] {R : Set (J → K')} (hR : CodimGE2 R) (σ : J → k) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧ ∀ τ : J → k, eval τ P ≠ 0 →
      (fun i => algebraMap k K' (τ i)) ∉ R ∧
      ∀ u : K', u ≠ 0 → (fun i => algebraMap k K' (σ i) + u * algebraMap k K' (τ i)) ∉ R := by
  classical
  obtain ⟨I, hI, hP⟩ := hR
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hFG : ∀ P ∈ I.minimalPrimes, ∃ F G : MvPolynomial J K', F ≠ 0 ∧ F ∈ P ∧ G ≠ 0 ∧
      ∀ (c : J → K'), (∀ p ∈ P, eval c p = 0) → ∀ u : K', u ≠ 0 →
        eval (fun i => (c i - algebraMap k K' (σ i)) / u) G = 0 := by
    intro P hPm
    haveI : P.IsPrime := hPm.1.1
    have hd := hP P hPm.1.1 hPm.1.2
    obtain ⟨F, hF, hFP⟩ := exists_ne_zero_mem P hd
    obtain ⟨G, hG, hG'⟩ := exists_line_relation P hd (fun i => algebraMap k K' (σ i))
    exact ⟨F, G, hF, hFP, hG, hG'⟩
  choose! F G hF hFP hG hG' using hFG
  let H : MvPolynomial J K' := ∏ P ∈ hfin.toFinset, (F P * G P)
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP' =>
    mul_ne_zero (hF P (hfin.mem_toFinset.mp hP')) (hG P (hfin.mem_toFinset.mp hP'))
  obtain ⟨Pk, hPk, hdesc⟩ := descent_aux (k := k) H hH
  refine ⟨Pk, hPk, fun τ hτ => ?_⟩
  have hHτ := hdesc τ hτ
  have key : ∀ c ∈ R, ∃ P ∈ I.minimalPrimes, ∀ p ∈ P, eval c p = 0 := by
    intro c hc
    have hker : I ≤ RingHom.ker (eval c) := fun p hp => by simpa using hI c hc p hp
    obtain ⟨P, hPm, hPle⟩ := Ideal.exists_minimalPrimes_le hker
    exact ⟨P, hPm, fun p hp => by simpa using hPle hp⟩
  constructor
  · intro hmem
    obtain ⟨P, hPm, hz⟩ := key _ hmem
    apply hHτ
    simp only [H, map_prod]
    refine Finset.prod_eq_zero (hfin.mem_toFinset.mpr hPm) ?_
    rw [map_mul, hz _ (hFP P hPm), zero_mul]
  · intro u hu hmem
    obtain ⟨P, hPm, hz⟩ := key _ hmem
    apply hHτ
    simp only [H, map_prod]
    refine Finset.prod_eq_zero (hfin.mem_toFinset.mpr hPm) ?_
    have := hG' P hPm _ hz u hu
    have hfun : (fun i => (algebraMap k K' (σ i) + u * algebraMap k K' (τ i) -
        algebraMap k K' (σ i)) / u) = fun i => algebraMap k K' (τ i) := by
      funext i; field_simp; ring
    rw [hfun] at this
    rw [map_mul, this, mul_zero]

end KLOS.Lsim.Dense

end
