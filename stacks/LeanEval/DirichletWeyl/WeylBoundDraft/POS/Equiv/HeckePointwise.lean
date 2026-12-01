module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexDomainIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore

set_option maxSynthPendingDepth 3

/-!
# Pointwise (non-`L²`) unfolding for the prime Hecke operator

Pointwise analogue of `PrimeHeckeOrbitUnfolding` / `PrimeHeckeSymmetry` for bounded continuous `Γ₀(q)`-invariant
functions (trivial character): the Rankin-type unfolding
`∑_j ∫_{Γ₀\ℍ} F(α_j z) conj G(z) = star ∑_j ∫_{Γ₀\ℍ} G(α_j z) conj F(z)`
and the resulting `Γ₀(q)`-level switch `⟨T_p F, G⟩ = ⟨F, T_p G⟩`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv.HeckePointwise
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance
open PrimeHeckeAction PrimeHeckeProjectiveAction PrimeHeckeOrbit PrimeHeckeOrbitUnfolding PrimeHeckeStabilizer
open PrimeHeckeAdjointAlgebra
open CongruenceSubgroup MeasureTheory HyperbolicQuotient
open scoped MatrixGroups Pointwise

variable (p : ℕ) [Fact p.Prime] {q : ℕ} (hpq : p.Coprime q)

/-- The `i`-th branch term of the pairing. -/
def term (F G : UpperHalfPlane → ℂ) (i : Index p) (z : UpperHalfPlane) : ℂ :=
  F (real p i • z) * star (G z)

include hpq in
lemma weight_one (i : Index p) : weight p (1 : DirichletCharacter ℂ q) i = 1 := by
  induction i using OnePoint.rec with
  | infty =>
    rw [weight_infty, inv_one, MulChar.one_apply, one_pow]
    exact (ZMod.isUnit_iff_coprime p q).mpr hpq
  | coe b => exact weight_coe p _ b

include hpq in
lemma apply_eq (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) F z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Index p, F (real p i • z) := by
  simp only [PrimeHeckeAction.apply, PrimeHeckeAction.sum, weight_one p hpq, one_mul]

lemma real_factorization' (σ : PrimeHeckeRepresentatives.SL2) (i : Index p) :
    real p i * mapGL ℝ σ = mapGL ℝ (PrimeHeckeReduction.gamma p σ i) * real p (reindex p σ i) := by
  apply GeneralLinearGroup.ext
  intro j k
  have h := congrArg (fun M : Mat2 => (M j k : ℝ)) (PrimeHeckeReduction.gamma_factorization p σ i)
  have hm (a : PrimeHeckeRepresentatives.SL2) (j k : Fin 2) : (mapGL ℝ a) j k=(a j k : ℝ) := rfl
  simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,real_entry,hm,
    Int.cast_add,Int.cast_mul] using h.symm

lemma point_factorization' (σ : PrimeHeckeRepresentatives.SL2) (i : Index p) (z : UpperHalfPlane) :
    real p i • (σ • z) = (PrimeHeckeReduction.gamma p σ i) • (real p (reindex p σ i) • z) := by
  change real p i • ((mapGL ℝ σ) • z) =
    (mapGL ℝ (PrimeHeckeReduction.gamma p σ i)) • (real p (reindex p σ i) • z)
  rw [← mul_smul, real_factorization' p, mul_smul]

variable {F G : UpperHalfPlane → ℂ}

include hpq in
lemma term_gamma0 (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z) (i : Index p) (g : Gamma0 q) (z : UpperHalfPlane) :
    term p F G i (g.val • z) = term p F G (reindex p g.val i) z := by
  unfold term
  rw [point_factorization' p g.val i z, hG g z]
  exact congrArg (· * star (G z)) (hF (gamma0 p hpq g i) _)

include hpq in
lemma term_smul (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (i : Index p) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    term p F G i (g • z) = term p F G (g⁻¹ • i) z := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  rw [← map_inv,projection_smul]
  simpa only [Subgroup.coe_inv,inv_inv,gamma0Projection_smul] using!
    term_gamma0 p hpq hF hG i a z

include hpq in
lemma term_invariant (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (i : Index p) (h : stabilizer p (q := q) i) (z : UpperHalfPlane) :
    term p F G i (h • z) = term p F G i z := by
  have hh : h.val⁻¹ • i=i := MulAction.mem_stabilizer_iff.mp ((stabilizer p i).inv_mem h.property)
  change term p F G i (h.val • z)=_
  rw [term_smul p hpq hF hG, hh]

variable [NeZero q]

include hpq in
lemma term_coset_integrable (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z) (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q))
    (i : Index p) :
    IntegrableOn (term p F G i) (PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q)) := by
  let : Fintype (effectiveGamma0 q ⧸ stabilizer p (q := q) i) :=
    Fintype.ofEquiv (Index p) (cosetEquiv p q hpq i).symm
  apply integrableOn_finite_iUnion.mpr
  intro x
  apply ((measurePreserving_smul (Quotient.out x)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mpr
  simpa only [Function.comp_def,term_smul p hpq hF hG,inv_inv] using
    hint (Quotient.out x • i)

include hpq in
lemma sum_integral_unfold (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z) (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q))
    (i : Index p) :
    (∑ j : Index p, ∫ z in gamma0Domain q, term p F G j z) =
      ∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) i) (gamma0Domain q),
        term p F G i z := by
  let : Fintype (effectiveGamma0 q ⧸ stabilizer p (q := q) i) :=
    Fintype.ofEquiv (Index p) (cosetEquiv p q hpq i).symm
  have h := PoincareUnfolding.integral_coset_unfold (stabilizer p (q := q) i)
    (measurableSet_gamma0Domain q) (gamma0Domain_fundamental q)
    (fun g hg => gamma0Domain_disjoint g hg) (coset_fundamental p i)
    (term_invariant p hpq hF hG i) (term_coset_integrable p hpq hF hG hint i)
  simp only [term_smul p hpq hF hG,inv_inv] at h
  have hsum (z : UpperHalfPlane) :
      (∑' x : effectiveGamma0 q ⧸ stabilizer p (q := q) i,
        term p F G (Quotient.out x • i) z) = ∑ j : Index p, term p F G j z := by
    calc
      _ = ∑' x : effectiveGamma0 q ⧸ stabilizer p (q := q) i,
          term p F G (cosetEquiv p q hpq i x) z := by
        apply tsum_congr
        intro x
        rw [cosetEquiv_out]
      _ = _ := ((cosetEquiv p q hpq i).tsum_eq (fun j => term p F G j z)).trans (tsum_fintype _)
  simp_rw [hsum] at h
  rw [integral_finsetSum _ (fun j _ => hint j)] at h
  exact h

lemma term_switch (z : UpperHalfPlane) :
    term p F G ∞ z = star (term p G F ((0 : ZMod p) : Index p) (real p ∞ • z)) := by
  simp only [term, ← inverse_infty, inv_smul_smul, star_mul, star_star]

include hpq in
lemma integral_switch (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z) :
    (∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q),
      term p F G ∞ z) =
        star (∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p))
          (gamma0Domain q), term p G F ((0 : ZMod p) : Index p) z) := by
  simp_rw [term_switch p]
  calc
    _ = ∫ z in real p ∞ • PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q),
        star (term p G F ((0 : ZMod p) : Index p) z) :=
      ((measurePreserving_smul (real p ∞) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) (fun z => star (term p G F ((0 : ZMod p) : Index p) z)) _).symm
    _ = ∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p)) (gamma0Domain q),
        star (term p G F ((0 : ZMod p) : Index p) z) :=
      (PrimeHeckeSymmetry.transported_fundamental p hpq).setIntegral_eq
        (coset_fundamental p ((0 : ZMod p) : Index p))
        (fun k z => congrArg star (term_invariant p hpq hG hF ((0 : ZMod p) : Index p) k z))
    _ = _ := integral_conj

include hpq in
/-- The branch integrals over `gamma0Domain q` satisfy `J(F,G) = star J(G,F)`. -/
lemma sum_integral_switch (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q))
    (hint' : ∀ i, IntegrableOn (term p G F i) (gamma0Domain q)) :
    (∑ j : Index p, ∫ z in gamma0Domain q, term p F G j z) =
      star (∑ j : Index p, ∫ z in gamma0Domain q, term p G F j z) := by
  rw [sum_integral_unfold p hpq hF hG hint ∞, sum_integral_unfold p hpq hG hF hint' ((0 : ZMod p) : Index p),
    integral_switch p hpq hF hG]

lemma integrableOn_star {f : UpperHalfPlane → ℂ} {s : Set UpperHalfPlane} (h : IntegrableOn f s) :
    IntegrableOn (fun z => star (f z)) s :=
  h.norm.mono' (Integrable.aestronglyMeasurable h).star (Filter.Eventually.of_forall fun z => by simp)

include hpq in
/-- Branch integrability of `(F, G)` on `gamma0Domain q` implies that of the swapped pair `(G, F)`
(unfolding + the `∞ ↔ 0` transport). -/
lemma term_swap_integrable (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q)) (j : Index p) :
    IntegrableOn (term p G F j) (gamma0Domain q) := by
  have h1 := term_coset_integrable p hpq hF hG hint ∞
  have h2 : IntegrableOn (term p G F ((0 : ZMod p) : Index p))
      (real p ∞ • PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q)) := by
    refine ((measurePreserving_smul (real p ∞) volume).integrableOn_image
      (measurableEmbedding_const_smul _)).mpr ?_
    have : (term p G F ((0 : ZMod p) : Index p)) ∘ (fun z => real p ∞ • z) =
        fun z => star (term p F G ∞ z) := funext fun z => by
      simp only [Function.comp_apply, term_switch p z, star_star]
    rw [this]
    exact integrableOn_star h1
  have h3 : IntegrableOn (term p G F ((0 : ZMod p) : Index p))
      (PoincareUnfolding.cosetDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p)) (gamma0Domain q)) :=
    ((PrimeHeckeSymmetry.transported_fundamental p hpq).integrableOn_iff
      (coset_fundamental p ((0 : ZMod p) : Index p))
      (fun k z => term_invariant p hpq hG hF ((0 : ZMod p) : Index p) k z)).mp h2
  obtain ⟨x, hx⟩ := (cosetEquiv p q hpq ((0 : ZMod p) : Index p)).surjective j
  rw [cosetEquiv_out] at hx
  subst hx
  have h4 : IntegrableOn (term p G F ((0 : ZMod p) : Index p))
      ((Quotient.out x)⁻¹ • gamma0Domain q) :=
    h3.mono_set (fun _ hz => Set.mem_iUnion.mpr ⟨x, hz⟩)
  have h5 := ((measurePreserving_smul (Quotient.out x)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mp h4
  simpa only [Function.comp_def, term_smul p hpq hG hF, inv_inv] using h5

include hpq in
/-- **Switch over `gamma0Domain q`** (trivial character, bounded continuous `Γ₀(q)`-invariant `F`, `G`). -/
theorem switch_gamma0Domain (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z) (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q)) :
    ∫ z in gamma0Domain q, star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) F z) * G z =
      ∫ z in gamma0Domain q, star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) G z := by
  have hint' := term_swap_integrable p hpq hF hG hint
  have hc : star ((Real.sqrt p : ℂ)⁻¹) = (Real.sqrt p : ℂ)⁻¹ := by
    simp [Complex.star_def]
  have e1 : ∀ z, star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) F z) * G z =
      (Real.sqrt p : ℂ)⁻¹ * star (∑ i : Index p, term p F G i z) := by
    intro z
    simp only [apply_eq p hpq, term, star_mul', star_sum, star_star, hc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have e2 : ∀ z, star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) G z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Index p, term p G F i z := by
    intro z
    simp only [apply_eq p hpq, term, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have h1 : (∫ z in gamma0Domain q, star (∑ i : Index p, term p F G i z)) =
      star (∫ z in gamma0Domain q, ∑ i : Index p, term p F G i z) := integral_conj
  rw [h1, integral_finsetSum _ (fun j _ => hint j), integral_finsetSum _ (fun j _ => hint' j),
    sum_integral_switch p hpq hF hG hint hint', star_star]

include hpq in
/-- The two Hecke pairings are integrable on `gamma0Domain q` once the branch terms are. -/
lemma integrable_pairings (hF : ∀ (g : Gamma0 q) z, F (g.val • z) = F z)
    (hG : ∀ (g : Gamma0 q) z, G (g.val • z) = G z)
    (hint : ∀ i, IntegrableOn (term p F G i) (gamma0Domain q)) :
    IntegrableOn (fun z => star (PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) F z) * G z)
        (gamma0Domain q) ∧
      IntegrableOn (fun z => star (F z) * PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ q) G z)
        (gamma0Domain q) := by
  have hint' := term_swap_integrable p hpq hF hG hint
  have hc : star ((Real.sqrt p : ℂ)⁻¹) = (Real.sqrt p : ℂ)⁻¹ := by
    simp [Complex.star_def]
  constructor
  · have := (integrableOn_star (integrable_finset_sum Finset.univ (fun i _ => hint i))).const_mul ((Real.sqrt p : ℂ)⁻¹)
    refine IntegrableOn.congr_fun this (fun z _ => ?_) (measurableSet_gamma0Domain q)
    simp only [apply_eq p hpq, term, star_mul', star_sum, star_star, hc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · have := (integrable_finset_sum Finset.univ (fun i _ => hint' i)).const_mul ((Real.sqrt p : ℂ)⁻¹)
    refine IntegrableOn.congr_fun this (fun z _ => ?_) (measurableSet_gamma0Domain q)
    simp only [apply_eq p hpq, term, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

/-- A continuous `Γ₀(N)`-invariant function with decay at every cusp is bounded. -/
lemma bounded_of_decay (N : ℕ) [NeZero N] {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ g ∈ Gamma0 N, ∀ z, F (g • z) = F z) (hd : TernaryThetaDomainPairing.AllCuspDecay F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C := by
  have hσ : ∀ σ : SL(2,ℤ), ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ ModularGroup.fd, ‖F (σ • z)‖ ≤ B := by
    intro σ
    obtain ⟨A,hA,b,hb,Y,hY⟩ := hd σ
    have hc : Continuous (fun z : UpperHalfPlane => ‖F (σ • z)‖) :=
      (hFc.comp (continuous_const_smul (σ : GL (Fin 2) ℝ))).norm
    obtain ⟨D,hD⟩ := ((CuspCompactCore.truncated_compact (max 0 Y)).image hc).bddAbove
    refine ⟨max D 0 + A, by positivity, fun z hz => ?_⟩
    by_cases h : z.im ≤ max 0 Y
    · exact (hD ⟨z,⟨hz,h⟩,rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hA))
    · have hY' : Y ≤ z.im := (le_max_right 0 Y).trans (lt_of_not_ge h).le
      calc _ ≤ A * Real.exp (-b*z.im) := hY z hY'
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [z.im_pos])) hA
        _ ≤ _ := by linarith [le_max_right D 0]
  let _ := Fintype.ofFinite (SL(2,ℤ) ⧸ Gamma0 N)
  choose B hB0 hBd using fun k : SL(2,ℤ) ⧸ Gamma0 N => hσ (Quotient.out k)⁻¹
  refine ⟨∑ k, B k, Finset.sum_nonneg fun k _ => hB0 k, fun w => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd w
  have hmem : (Quotient.out (g : SL(2,ℤ) ⧸ Gamma0 N))⁻¹ * g ∈ Gamma0 N :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g : SL(2,ℤ) ⧸ Gamma0 N))
  set k : SL(2,ℤ) ⧸ Gamma0 N := (g : SL(2,ℤ) ⧸ Gamma0 N)
  set h := (Quotient.out k)⁻¹ * g with hh
  have h1 : h⁻¹ * (Quotient.out k)⁻¹ * g = 1 := by simp only [hh]; group
  have hw : w = h⁻¹ • ((Quotient.out k)⁻¹ • (g • w)) := by
    rw [smul_smul, smul_smul, h1, one_smul]
  rw [hw, hFi _ (inv_mem hmem)]
  exact (hBd k _ hg).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ k))

/-- A continuous bounded function is integrable over the (finite-volume) domain `gamma0Domain q`. -/
lemma integrableOn_of_bounded {f : UpperHalfPlane → ℂ} (hc : Continuous f) (C : ℝ)
    (hb : ∀ z, ‖f z‖ ≤ C) : IntegrableOn f (gamma0Domain q) :=
  (integrableOn_const (gamma0Domain_finite_positive_volume q).2.ne (C := C)).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- Integrals over the principal domain `domain N` are `coveringDegree N` times those over `gamma0Domain N`. -/
lemma integral_domain (N : ℕ) [NeZero N] (f : UpperHalfPlane → ℂ)
    (hf : ∀ g ∈ Gamma0 N, ∀ z, f (g • z) = f z) (hi : IntegrableOn f (gamma0Domain N)) :
    ∫ z in TernaryThetaPrincipalDomain.domain N, f z =
      (TernaryThetaPrincipalDomain.coveringDegree N : ℂ) * ∫ z in gamma0Domain N, f z := by
  refine FiniteIndexDomainIntegral.integral_subgroup (effectiveGamma0 N)
    (TernaryThetaPrincipalDomain.group N) (TernaryThetaPrincipalDomain.group_le N) f ?_ hi
  intro g z
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective N g
  exact hf a.val a.property z

omit [NeZero q] in
/-- Every branch point `α_j z` has imaginary part at least `Im z / p`. -/
lemma im_real_ge (j : Index p) (z : UpperHalfPlane) : z.im / p ≤ (real p j • z).im := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hz := z.im_pos
  induction j using OnePoint.rec with
  | infty =>
    have h := congrArg Complex.im (infinite_point p z)
    have h' : (real p ∞ • z).im = p * z.im := by simpa using h
    rw [h']
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 ≤ (p:ℝ) * p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hz.le]
  | coe b =>
    have h := congrArg Complex.im (finite_point p b z)
    have h' : (real p (b : Index p) • z).im = z.im / p := by
      simpa only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero,
        UpperHalfPlane.coe_im] using h
    rw [h']

end DirichletWeylBound.POS.Equiv.HeckePointwise
