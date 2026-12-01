module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEisensteinGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEisensteinFiniteGram
open Complex MeasureTheory Set CompactQuotientL2 PoincareDomainL2
open OriginalChannelStandardDensity OriginalChannelProjection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma standard_add (F G : DomainL2 q) :
    standardTransform χ hχ (F+G) =ᵐ[volume]
      fun t => standardTransform χ hχ F t+standardTransform χ hχ G t := by
  have hh := rescale_ae (Lp.coeFn_add (channelTransform χ hχ F) (channelTransform χ hχ G))
  filter_upwards [hh] with t ht
  change channelTransform χ hχ (F+G) (t/(2*Real.pi)) = _
  rw [map_add]
  exact ht

lemma standard_smul (a : ℂ) (F : DomainL2 q) :
    standardTransform χ hχ (a • F) =ᵐ[volume]
      fun t => a*standardTransform χ hχ F t := by
  have hh := rescale_ae (Lp.coeFn_smul a (channelTransform χ hχ F))
  filter_upwards [hh] with t ht
  change channelTransform χ hχ (a • F) (t/(2*Real.pi)) = _
  rw [map_smul]
  exact ht

lemma standard_sum {κ : Type*} (s : Finset κ) (a : κ → ℂ) (F : κ → DomainL2 q) :
    standardTransform χ hχ (∑ i∈s, a i • F i) =ᵐ[volume]
      fun t => ∑ i∈s, a i*standardTransform χ hχ (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [rescale_ae (Lp.coeFn_zero ℂ 2 volume)] with t ht
    change channelTransform χ hχ (∑i∈(∅ : Finset κ),a i • F i) (t/(2*Real.pi)) = _
    simp only [Finset.sum_empty,map_zero]
    exact ht
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [standard_add χ hχ (a i • F i) (∑ j∈s,a j • F j),
      standard_smul χ hχ (a i) (F i),ih] with t hadd hsm hsum
    rw [hadd,hsm,hsum]

variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℤ) (φ : κ → ℝ → ℂ)
  (hφ : ∀i,Continuous (φ i)) {l u : ℝ} (hl : 0<l)
  (hs : ∀i,Function.support (φ i)⊆Icc l u)

/-- A finite original Poincare vector with arbitrary complex amplitudes. -/
def vector : DomainL2 q := ∑i∈s,a i • value χ (n i) (φ i) (hφ i) hl (hs i)

/-- Literal finite sum of genuine continued-Eisenstein pairings. -/
def density (t : ℝ) : ℂ := ∑i∈s,a i*OriginalEisensteinGram.coefficient χ
  (value χ (n i) (φ i) (hφ i) hl (hs i)) t

omit [NeZero q] in
/-- The actual L2 representative agrees almost everywhere with the literal finite sum. -/
lemma vector_ae :
    (vector χ s a n φ hφ hl hs : UpperHalfPlane → ℂ) =ᵐ[
      volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      fun z => ∑i∈s,a i*value χ (n i) (φ i) (hφ i) hl (hs i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q))] with z hz
    simpa only [vector,Finset.sum_empty,Pi.zero_apply] using hz
  | @insert i s hi ih =>
    have hv : vector χ (insert i s) a n φ hφ hl hs =
        a i • value χ (n i) (φ i) (hφ i) hl (hs i)+vector χ s a n φ hφ hl hs := by
      simp only [vector,Finset.sum_insert hi]
    rw [hv]
    filter_upwards [Lp.coeFn_add (a i • value χ (n i) (φ i) (hφ i) hl (hs i))
      (vector χ s a n φ hφ hl hs),
      Lp.coeFn_smul (a i) (value χ (n i) (φ i) (hφ i) hl (hs i)),ih] with z hz hm ht
    simpa only [Finset.sum_insert hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hm,ht] using hz

include hχ in
/-- The continued Eisenstein pairing is absolutely integrable for every actual finite vector. -/
lemma integrable_pair (t : ℝ) :
    IntegrableOn (fun z : UpperHalfPlane =>
      conj (EisensteinContinuation.continuedE χ (EisensteinCriticalDomain.criticalPoint t) (z.re,z.im))*
      vector χ s a n φ hφ hl hs z) (HyperbolicQuotient.gamma0Domain q) := by
  have hh := integrable_finsetSum s (fun i hi =>
    (OriginalEisensteinGram.integrable_pair χ hχ (n i) (φ i) (hφ i) hl (hs i) t).const_mul (a i))
  apply hh.congr
  filter_upwards [vector_ae χ s a n φ hφ hl hs] with z hz
  rw [hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

include hχ in
/-- Finite spectral density equals the literal continued-Eisenstein integral of the actual vector. -/
lemma density_eq_pair (t : ℝ) :
    density χ s a n φ hφ hl hs t =
      OriginalEisensteinGram.coefficient χ (vector χ s a n φ hφ hl hs) t := by
  unfold density OriginalEisensteinGram.coefficient
  have hh := integral_finsetSum s (fun i hi =>
    (OriginalEisensteinGram.integrable_pair χ hχ (n i) (φ i) (hφ i) hl (hs i) t).const_mul (a i))
  rw [show (∑i∈s,a i*(∫z in HyperbolicQuotient.gamma0Domain q,
      conj (EisensteinContinuation.continuedE χ (EisensteinCriticalDomain.criticalPoint t) (z.re,z.im))*
        value χ (n i) (φ i) (hφ i) hl (hs i) z)) =
      ∫z in HyperbolicQuotient.gamma0Domain q,∑i∈s,a i*(
      conj (EisensteinContinuation.continuedE χ (EisensteinCriticalDomain.criticalPoint t) (z.re,z.im))*
        value χ (n i) (φ i) (hφ i) hl (hs i) z) by
    rw [hh]
    simp only [integral_const_mul]]
  apply integral_congr_ae
  filter_upwards [vector_ae χ s a n φ hφ hl hs] with z hz
  rw [hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma standard_vector :
    standardTransform χ hχ (vector χ s a n φ hφ hl hs) =ᵐ[volume]
      density χ s a n φ hφ hl hs := by
  have hh := standard_sum χ hχ s a (fun i => value χ (n i) (φ i) (hφ i) hl (hs i))
  have he := (ae_all_iff.mpr (fun i : {i // i∈s} =>
    OriginalEisensteinGram.standardTransform_ae χ hχ (n i) (φ i) (hφ i) hl (hs i)))
  filter_upwards [hh,he] with t ht he
  rw [vector] at *
  rw [ht]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he ⟨i,hi⟩]

include hχ in
lemma integrable_density_sq :
    Integrable (fun t => ‖density χ s a n φ hφ hl hs t‖^2) volume := by
  apply (OriginalChannelStandardDensity.integrable_norm_sq χ hχ (vector χ s a n φ hφ hl hs)).congr
  filter_upwards [standard_vector χ hχ s a n φ hφ hl hs] with t ht
  rw [ht]

omit [NeZero q] in
/-- Actual squared norm is the amplitude-weighted finite original geometric Gram matrix. -/
theorem norm_sq_geometric :
    ‖vector χ s a n φ hφ hl hs‖^2 =
      (∑j∈s,∑i∈s,conj (a j)*a i*PoincareGram.gram χ (n i) (n j) (φ i) (φ j)).re := by
  calc
    _ = (inner ℂ (vector χ s a n φ hφ hl hs) (vector χ s a n φ hφ hl hs)).re :=
      norm_sq_eq_re_inner (𝕜:=ℂ) _
    _ = _ := congrArg Complex.re ?_
  unfold vector
  rw [sum_inner]
  simp only [inner_smul_left,inner_sum,inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [gram_eq_inner χ (n i) (n j) (φ i) (φ j) (hφ i) (hφ j) hl hl (hs i) (hs j)]
  ring

include hχ in
/-- Exact finite-family norm decomposition with the actual remaining orthogonal norm. -/
theorem norm_sq_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    ‖vector χ s a n φ hφ hl hs‖^2 =
      (∑'j,‖∑i∈s,a i*OriginalPoincareParseval.coefficient χ e
        (value χ (n i) (φ i) (hφ i) hl (hs i)) j‖^2)+
      (2*Real.pi)⁻¹*(∫t : ℝ,‖density χ s a n φ hφ hl hs t‖^2)+
      ‖OriginalChannelParseval.residual χ hχ (vector χ s a n φ hφ hl hs)‖^2 := by
  have h := OriginalChannelParseval.norm_sq_identity χ hχ e (vector χ s a n φ hφ hl hs)
  have heq : (∫t : ℝ,‖standardTransform χ hχ (vector χ s a n φ hφ hl hs) t‖^2)=
      ∫t : ℝ,‖density χ s a n φ hφ hl hs t‖^2 := by
    apply integral_congr_ae
    filter_upwards [standard_vector χ hχ s a n φ hφ hl hs] with t ht
    rw [ht]
  rw [heq] at h
  simpa only [OriginalPoincareParseval.coefficient,vector,inner_sum,inner_smul_right] using h

/-- Absolute convergence of the finite-amplitude discrete squared density. -/
lemma summable_cusp_sq {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    Summable (fun j => ‖∑i∈s,a i*OriginalPoincareParseval.coefficient χ e
      (value χ (n i) (φ i) (hφ i) hl (hs i)) j‖^2) := by
  have h := OriginalPoincareParseval.absolute_series χ e
    (vector χ s a n φ hφ hl hs) (vector χ s a n φ hφ hl hs)
  simpa only [norm_mul,norm_conj,← pow_two,OriginalPoincareParseval.coefficient,
    vector,inner_sum,inner_smul_right] using h

include hχ in
/-- A genuine finite-family Eisenstein/cusp inequality against the original geometric Gram matrix. -/
theorem bessel {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    (∑'j,‖∑i∈s,a i*OriginalPoincareParseval.coefficient χ e
      (value χ (n i) (φ i) (hφ i) hl (hs i)) j‖^2)+
      (2*Real.pi)⁻¹*(∫t : ℝ,‖density χ s a n φ hφ hl hs t‖^2) ≤
      (∑j∈s,∑i∈s,conj (a j)*a i*PoincareGram.gram χ (n i) (n j) (φ i) (φ j)).re := by
  have h := OriginalChannelParseval.joint_bessel χ hχ e (vector χ s a n φ hφ hl hs)
  have heq : (∫t : ℝ,‖standardTransform χ hχ (vector χ s a n φ hφ hl hs) t‖^2)=
      ∫t : ℝ,‖density χ s a n φ hφ hl hs t‖^2 := by
    apply integral_congr_ae
    filter_upwards [standard_vector χ hχ s a n φ hφ hl hs] with t ht
    rw [ht]
  rw [heq,norm_sq_geometric χ s a n φ hφ hl hs] at h
  simpa only [OriginalPoincareParseval.coefficient,vector,inner_sum,inner_smul_right] using h

end DirichletWeylBound.OriginalEisensteinFiniteGram
