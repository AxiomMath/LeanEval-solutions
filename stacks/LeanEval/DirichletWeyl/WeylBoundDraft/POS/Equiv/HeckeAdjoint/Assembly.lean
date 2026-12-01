module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.WeilIntertwine
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteVectorPetersson

set_option maxSynthPendingDepth 3

/-!
# EQ-T3, step (SA): assembly of `⟨𝒯_p A, B⟩ = ⟨A, 𝒯_p B⟩`

Hecke's double coset argument, on the level of per-coset densities (see `WeilIntertwine`):

1. `⟨𝒯A,B⟩ = ∫_{fdo} Σ_c Φ_c`  (finite sum, integrability: `A` polynomial growth, `B` rapid);
2. `Σ_c Φ_c = Σ_{γ ∈ Γ₀(p²)\Γ} Φ_dil(γ·)` (`Φ_c(γτ) = Φ_{cγ}(τ)`, the scalar coset contributes `0`, the other
   cosets form the orbit of `dil` with stabiliser `Γ₀(p²)`), so by unfolding (U) `= ∫_{D(Γ₀(p²))} Φ_dil`;
3. change of variables `τ' = p²τ` (`D(Γ₀(p²)) ↦ D' = p² D`, a fundamental domain for `Stab(shift 0)`) and
   `Φ_dil(τ) = Ψ_{shift 0}(p²τ)` (adjugate identity (W2)): `= ∫_{D'} Ψ_{shift 0}`;
4. `Ψ_{shift 0}` is `Stab(shift 0)`-invariant, so `∫_{D'} = ∫_{D(Stab shift 0)}` (any two fundamental domains), and
   unfolding backwards (U) `= ∫_{fdo} Σ_c Ψ_c = ⟨A, 𝒯B⟩`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane MeasureTheory HyperbolicQuotient
open scoped MatrixGroups

variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2 * N))

section Integrability
open ThetaPrimeRealScaling RapidPeterssonPairing HalfPlaneRapidDecay

omit [Fact p.Prime] [NeZero N] in
private lemma continuous_point (a : ℝ) (ha : 0 < a) (b : ℝ) : Continuous (point a ha b) := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun τ : ℍ => (a : ℂ) * (τ : ℂ) + (b : ℂ)
  fun_prop

/-- A continuous function is bounded along `τ ↦ point a b τ` on the part of `fdo` where `Im ≤ 1/2`. -/
private lemma exists_bound_strip {F : ℍ → ℂ} (hF : Continuous F) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ∃ M : ℝ, ∀ τ ∈ ModularGroup.fdo, a * τ.im ≤ 1 / 2 → ‖F (point a ha b τ)‖ ≤ M := by
  set R : ℝ := a / 2 + |b|
  let S : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) ''
    (Set.Icc (-R) R ×ˢ Set.Icc (a / 2) (1 / 2))
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hSr : S ⊆ Set.range ((↑) : ℍ → ℂ) := by
    rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    refine ⟨⟨(x : ℂ) + y * Complex.I, ?_⟩, rfl⟩
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im]
    simp only [Set.mem_Icc] at hy
    linarith [hy.1]
  have hK : IsCompact (((↑) : ℍ → ℂ) ⁻¹' S) := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff, Set.image_preimage_eq_of_subset hSr]
    exact hS
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M, fun τ hτ hτ' => hM _ ?_⟩
  have hre := ModularGroup.abs_two_mul_re_lt_one_of_mem_fdo hτ
  have him := fdo_height hτ
  have hre' : |τ.re| ≤ 1 / 2 := by
    rw [abs_mul, abs_two] at hre; linarith
  have hab : |a * τ.re| ≤ a / 2 := by
    rw [abs_mul, abs_of_pos ha]; nlinarith
  have h1 := abs_le.mp hab
  have h2 := neg_abs_le b
  have h3 := le_abs_self b
  refine ⟨(a * τ.re + b, a * τ.im), ⟨⟨?_, ?_⟩, ⟨?_, hτ'⟩⟩, ?_⟩
  · simp only [R]; linarith
  · simp only [R]; linarith
  · nlinarith
  · apply Complex.ext <;> simp [point]

private lemma poly_transfer {F : ℍ → ℂ} (hF : Continuous F) (hP : PolyGrowth F) (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ∃ (C : ℝ) (k : ℕ), ∀ τ ∈ ModularGroup.fdo, ‖F (point a ha b τ)‖ ≤ C * τ.im ^ k := by
  obtain ⟨C, k, hC⟩ := hP
  obtain ⟨M, hM⟩ := exists_bound_strip hF a ha b
  refine ⟨|C| * a ^ k + |M| * 2 ^ k, k, fun τ hτ => ?_⟩
  have hy := fdo_height hτ
  have hy0 : 0 < τ.im := τ.im_pos
  by_cases h : 1 / 2 ≤ a * τ.im
  · have h1 := hC (point a ha b τ) (by rwa [point_im])
    rw [point_im, mul_pow] at h1
    calc _ ≤ C * (a ^ k * τ.im ^ k) := h1
      _ ≤ |C| * (a ^ k * τ.im ^ k) := by gcongr; exact le_abs_self _
      _ = |C| * a ^ k * τ.im ^ k := by ring
      _ ≤ _ := by
        have : 0 ≤ |M| * 2 ^ k * τ.im ^ k := by positivity
        nlinarith
  · have h1 := hM τ hτ (not_le.mp h).le
    have h2 : (1 : ℝ) ≤ (2 * τ.im) ^ k := one_le_pow₀ (by linarith)
    calc _ ≤ M := h1
      _ ≤ |M| := le_abs_self _
      _ ≤ |M| * (2 * τ.im) ^ k := le_mul_of_one_le_right (abs_nonneg _) h2
      _ = |M| * 2 ^ k * τ.im ^ k := by rw [mul_pow]; ring
      _ ≤ _ := by
        have : 0 ≤ |C| * a ^ k * τ.im ^ k := by positivity
        nlinarith [le_abs_self C, pow_pos ha k, pow_pos hy0 k]

private lemma rapid_transfer {F : ℍ → ℂ} (hF : Continuous F) (hR : Rapid F) (a : ℝ) (ha : 0 < a) (b : ℝ)
    (n : ℕ) : ∃ C : ℝ, ∀ τ ∈ ModularGroup.fdo, τ.im ^ n * ‖F (point a ha b τ)‖ ≤ C := by
  obtain ⟨C0, hC0, hC⟩ := hR n
  obtain ⟨M, hM⟩ := exists_bound_strip hF a ha b
  refine ⟨C0 / a ^ n + (1 / (2 * a)) ^ n * |M|, fun τ hτ => ?_⟩
  have hy0 : 0 < τ.im := τ.im_pos
  by_cases h : 1 / 2 ≤ a * τ.im
  · have h1 := hC (point a ha b τ) (by rwa [point_im])
    rw [point_im, mul_pow] at h1
    have e : τ.im ^ n * ‖F (point a ha b τ)‖ = (a ^ n * τ.im ^ n * ‖F (point a ha b τ)‖) / a ^ n := by
      field_simp
    rw [e]
    have h3 : 0 ≤ (1 / (2 * a)) ^ n * |M| := by positivity
    have h4 := div_le_div_of_nonneg_right h1 (pow_pos ha n).le
    linarith
  · have h1 := hM τ hτ (not_le.mp h).le
    have h2 : τ.im ≤ 1 / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]; linarith [not_le.mp h]
    calc τ.im ^ n * ‖F (point a ha b τ)‖ ≤ (1 / (2 * a)) ^ n * |M| := by
          gcongr
          exact h1.trans (le_abs_self _)
      _ ≤ _ := by
        have : 0 ≤ C0 / a ^ n := by positivity
        linarith

/-- Every coset point is an affine map `τ ↦ a τ + b`, `a > 0`. -/
private lemma coset_point_affine (c : Coset p) :
    ∃ (a : ℝ) (ha : 0 < a) (b : ℝ), Coset.point p N c = point a ha b := by
  cases c with
  | dil => exact ⟨(p : ℝ) ^ 2, pow_pos (AffinePrimeKernelReindex.positive p) 2, 0, rfl⟩
  | shift β =>
    exact ⟨((p ^ 2 : ℕ) : ℝ)⁻¹, inv_pos.mpr (ThetaPrimeQuadraticFilter.positive _),
      (β.val : ℝ) * (4 * (N : ℝ)) ^ 2 / ((p ^ 2 : ℕ) : ℝ), rfl⟩
  | twist k =>
    refine ⟨1, one_pos, twistShift p N k, ?_⟩
    funext τ
    apply UpperHalfPlane.ext
    simp [Coset.point, shiftBy, point]

private lemma integrable_term {bb : Bool} {A' B' : ℍ → ℂ} (hA : Continuous A') (hB : Continuous B')
    (hAg : PolyGrowth A') (hBr : Rapid B') (κ : ℂ) (a : ℝ) (ha : 0 < a) (bs : ℝ) :
    IntegrableOn (fun τ => (weight bb τ : ℂ) * (κ * A' (point a ha bs τ) * star (B' τ)))
      ModularGroup.fdo := by
  obtain ⟨C, k, hC⟩ := poly_transfer hA hAg a ha bs
  obtain ⟨C', -, hC'⟩ := hBr (k + 2)
  have hcont : Continuous fun τ => (weight bb τ : ℂ) * (κ * A' (point a ha bs τ) * star (B' τ)) :=
    (Complex.continuous_ofReal.comp (continuous_weight bb)).mul
      ((continuous_const.mul (hA.comp (continuous_point a ha bs))).mul hB.star)
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne
    (C := 8 * ‖κ‖ * |C| * C')).mono' hcont.aestronglyMeasurable
  refine (ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet).mono fun τ hτ => ?_
  have hy := fdo_height hτ
  have hw := weight_bound bb τ hy
  have hw0 := (weight_pos bb τ).le
  have hA1 : ‖A' (point a ha bs τ)‖ ≤ |C| * τ.im ^ k :=
    (hC τ hτ).trans (by gcongr; exact le_abs_self _)
  have hB1 := hC' τ hy
  rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hw0]
  calc weight bb τ * (‖κ‖ * ‖A' (point a ha bs τ)‖ * ‖B' τ‖)
      ≤ (8 * τ.im ^ 2) * (‖κ‖ * (|C| * τ.im ^ k) * ‖B' τ‖) := by gcongr
    _ = 8 * ‖κ‖ * |C| * (τ.im ^ (k + 2) * ‖B' τ‖) := by ring
    _ ≤ 8 * ‖κ‖ * |C| * C' := by gcongr

private lemma integrable_term_star {bb : Bool} {A' B' : ℍ → ℂ} (hA : Continuous A') (hB : Continuous B')
    (hAg : PolyGrowth A') (hBr : Rapid B') (κ : ℂ) (a : ℝ) (ha : 0 < a) (bs : ℝ) :
    IntegrableOn (fun τ => (weight bb τ : ℂ) * (A' τ * star (κ * B' (point a ha bs τ))))
      ModularGroup.fdo := by
  obtain ⟨C, k, hC⟩ := hAg
  obtain ⟨C', hC'⟩ := rapid_transfer hB hBr a ha bs (k + 2)
  have hcont : Continuous fun τ => (weight bb τ : ℂ) * (A' τ * star (κ * B' (point a ha bs τ))) :=
    (Complex.continuous_ofReal.comp (continuous_weight bb)).mul
      (hA.mul (continuous_const.mul (hB.comp (continuous_point a ha bs))).star)
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne
    (C := 8 * ‖κ‖ * |C| * C')).mono' hcont.aestronglyMeasurable
  refine (ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet).mono fun τ hτ => ?_
  have hy := fdo_height hτ
  have hw := weight_bound bb τ hy
  have hw0 := (weight_pos bb τ).le
  have hA1 : ‖A' τ‖ ≤ |C| * τ.im ^ k := (hC τ hy).trans (by gcongr; exact le_abs_self _)
  have hB1 := hC' τ hτ
  rw [norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
  calc weight bb τ * (‖A' τ‖ * (‖κ‖ * ‖B' (point a ha bs τ)‖))
      ≤ (8 * τ.im ^ 2) * ((|C| * τ.im ^ k) * (‖κ‖ * ‖B' (point a ha bs τ)‖)) := by gcongr
    _ = 8 * ‖κ‖ * |C| * (τ.im ^ (k + 2) * ‖B' (point a ha bs τ)‖) := by ring
    _ ≤ 8 * ‖κ‖ * |C| * C' := by gcongr

end Integrability

/-- Integrability of the per-coset densities on `fdo` (`Im M_c τ ≥ 1/(2p²)` on `fdo`: `A` is continuous, hence
bounded on the compact part `1/(2p²) ≤ Im ≤ 1/2, |Re| ≤ C`, polynomially bounded above; `B` is rapid at `∞`;
`weight` is `y^{±1/2}` and `∫_{fdo} y^{n-2} < ∞` for rapid decay).  Hypotheses may be adjusted. -/
theorem integrableOn_cosetDensity (b : Bool) (c : Coset p) {A B : VecFun N}
    (hAc : ∀ r, Continuous (A r)) (hBc : ∀ r, Continuous (B r))
    (hAg : ∀ r, PolyGrowth (A r)) (hBr : ∀ r, HalfPlaneRapidDecay.Rapid (B r)) :
    IntegrableOn (cosetDensity p N h b c A B) ModularGroup.fdo := by
  obtain ⟨a, ha, bs, he⟩ := coset_point_affine p N c
  have : cosetDensity p N h b c A B = fun τ => ∑ r, (RapidPeterssonPairing.weight b τ : ℂ) *
      (Coset.coeff p b c * A (Coset.perm p N h c r) (ThetaPrimeRealScaling.point a ha bs τ) * star (B r τ)) := by
    funext τ; simp only [cosetDensity, he, Finset.mul_sum]
  rw [this]
  exact integrable_finset_sum _ fun r _ => integrable_term (hAc _) (hBc _) (hAg _) (hBr _) _ a ha bs

theorem integrableOn_cosetDensityStar (b : Bool) (c : Coset p) {A B : VecFun N}
    (hAc : ∀ r, Continuous (A r)) (hBc : ∀ r, Continuous (B r))
    (hAg : ∀ r, PolyGrowth (A r)) (hBr : ∀ r, HalfPlaneRapidDecay.Rapid (B r)) :
    IntegrableOn (cosetDensityStar p N h b c A B) ModularGroup.fdo := by
  obtain ⟨a, ha, bs, he⟩ := coset_point_affine p N c
  have : cosetDensityStar p N h b c A B = fun τ => ∑ r, (RapidPeterssonPairing.weight b τ : ℂ) *
      (A r τ * star (Coset.coeff p b c * B (Coset.perm p N h c r) (ThetaPrimeRealScaling.point a ha bs τ))) := by
    funext τ; simp only [cosetDensityStar, he, Finset.mul_sum]
  rw [this]
  exact integrable_finset_sum _ fun r _ => integrable_term_star (hAc _) (hBc _) (hAg _) (hBr _) _ a ha bs

/-- **Orbit unfolding.**  If `f_c(γτ) = f_{c·γ}(τ)`, `f_{twist 0} = 0`, then for any non-scalar `c₀`:
`∫_{fdo} Σ_c f_c = ∫_{D(Stab c₀)} f_{c₀}`.
Proof: by `Coset.exists_act_dil` and `Coset.act_twist_zero` the non-scalar cosets are `c₀·g_i⁻¹` for the coset
representatives `g_i` of `EffectiveModular ⧸ Stab(c₀)` (a bijection by orbit–stabiliser), `f_{c₀·g_i⁻¹}(τ) =
f_{c₀}(g_i⁻¹ τ)`; apply (U1) `setIntegral_subgroupDomain_eq_sum`. -/
theorem integral_fdo_sum_coset (f : Coset p → ℍ → ℂ)
    (hf : ∀ (g : SL(2, ℤ)) c τ, f c (g • τ) = f (Coset.act p N h g c) τ)
    (hf0 : f (.twist 0) = 0) (hint : ∀ c, IntegrableOn (f c) ModularGroup.fdo)
    (c₀ : Coset p) (hc₀ : c₀ ≠ .twist 0) :
    ∫ τ in ModularGroup.fdo, ∑ c, f c τ =
      ∫ τ in subgroupDomain (Coset.stabEff p N h c₀), f c₀ τ := by
  classical
  -- the right action of `SL₂(ℤ)` descends to the effective modular group
  have act_neg_one (c : Coset p) : Coset.act p N h (-1) c = c := by
    obtain ⟨g', hg'⟩ := Coset.act_spec p N h (-1) c
    exact (coset_eq_of_point p N h c _ g' (fun τ => by simpa using hg' τ)).symm
  have act_neg (g : SL(2, ℤ)) (c : Coset p) : Coset.act p N h (-g) c = Coset.act p N h g c := by
    have : -g = g * (-1) := by simp
    rw [this, Coset.act_mul, act_neg_one]
  let ℓ : EffectiveModular → SL(2, ℤ) := fun x => (effectiveProjection_surjective x).choose
  have hℓ : ∀ x, effectiveProjection (ℓ x) = x := fun x => (effectiveProjection_surjective x).choose_spec
  let A : EffectiveModular → Coset p → Coset p := fun x c => Coset.act p N h (ℓ x) c
  have A_proj (g : SL(2, ℤ)) (c : Coset p) : A (effectiveProjection g) c = Coset.act p N h g c := by
    have h1 : effectiveProjection (ℓ (effectiveProjection g) * g⁻¹) = 1 := by
      rw [map_mul, map_inv, hℓ, mul_inv_cancel]
    rcases (effectiveProjection_eq_one_iff _).mp h1 with h2 | h2
    · have : ℓ (effectiveProjection g) = g := by simpa [mul_inv_eq_one] using h2
      simp only [A, this]
    · have : ℓ (effectiveProjection g) = -g := by
        have := congrArg (· * g) h2; simpa using this
      simp only [A, this, act_neg]
  have A_mul (x y : EffectiveModular) (c : Coset p) : A (x * y) c = A y (A x c) := by
    obtain ⟨a, rfl⟩ := effectiveProjection_surjective x
    obtain ⟨b, rfl⟩ := effectiveProjection_surjective y
    rw [← map_mul, A_proj, A_proj, A_proj, Coset.act_mul]
  have A_one (c : Coset p) : A 1 c = c := by
    rw [← map_one effectiveProjection, A_proj, Coset.act_one]
  have A_inv (x : EffectiveModular) (c : Coset p) : A x⁻¹ (A x c) = c := by
    rw [← A_mul, mul_inv_cancel, A_one]
  have A_inv' (x : EffectiveModular) (c : Coset p) : A x (A x⁻¹ c) = c := by
    simpa using A_inv x⁻¹ c
  have A_twist (x : EffectiveModular) : A x (.twist 0) = .twist 0 := by
    obtain ⟨a, rfl⟩ := effectiveProjection_surjective x
    rw [A_proj, Coset.act_twist_zero]
  have A_stab (x : EffectiveModular) : x ∈ Coset.stabEff p N h c₀ ↔ A x c₀ = c₀ := by
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [A_proj]; exact hg
    · intro hx
      obtain ⟨a, rfl⟩ := effectiveProjection_surjective x
      rw [A_proj] at hx
      exact ⟨a, hx, rfl⟩
  have hfA (x : EffectiveModular) (τ : ℍ) (c : Coset p) : f c (x • τ) = f (A x c) τ := by
    rw [← hℓ x, effectiveProjection_smul, hf]
    simp only [A, hℓ]
  haveI := Coset.stabEff_finiteIndex p N h c₀
  letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Coset.stabEff p N h c₀)
  set H := Coset.stabEff p N h c₀
  let ψ : EffectiveModular ⧸ H → Coset p := fun i => A (Quotient.out i)⁻¹ c₀
  have hψ : ∀ i τ, f c₀ ((Quotient.out i : EffectiveModular)⁻¹ • τ) = f (ψ i) τ := fun i τ => hfA _ _ _
  have hsum : ∀ τ, ∑ c, f c τ = ∑ i : EffectiveModular ⧸ H, f (ψ i) τ := by
    intro τ
    rw [← Finset.sum_erase Finset.univ (f := fun c => f c τ) (a := .twist 0) (by simp [hf0])]
    symm
    refine Finset.sum_bij (fun i _ => ψ i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      refine Finset.mem_erase.mpr ⟨fun hc => hc₀ ?_, Finset.mem_univ _⟩
      have := congrArg (A (Quotient.out i : EffectiveModular)) hc
      rw [A_twist] at this
      rwa [show A _ (ψ i) = c₀ from A_inv' _ _] at this
    · intro i _ j _ hij
      have e : A ((Quotient.out i : EffectiveModular)⁻¹ * Quotient.out j) c₀ = c₀ := by
        rw [A_mul]
        have : A (Quotient.out i : EffectiveModular)⁻¹ c₀ = A (Quotient.out j : EffectiveModular)⁻¹ c₀ := hij
        rw [this]; exact A_inv' _ _
      rw [← Quotient.out_eq' i, ← Quotient.out_eq' j]
      exact (QuotientGroup.eq).mpr ((A_stab _).mpr e)
    · intro c hc
      have hc' := Finset.mem_erase.mp hc
      obtain ⟨g, hg⟩ := Coset.exists_act_dil p N h c hc'.1
      obtain ⟨g₀, hg₀⟩ := Coset.exists_act_dil p N h c₀ hc₀
      have hd : Coset.act p N h g₀⁻¹ c₀ = .dil := by
        rw [← hg₀, ← Coset.act_mul, mul_inv_cancel, Coset.act_one]
      have hcc : Coset.act p N h (g₀⁻¹ * g) c₀ = c := by
        rw [Coset.act_mul, hd, hg]
      set x := effectiveProjection (g₀⁻¹ * g)
      refine ⟨QuotientGroup.mk x⁻¹, Finset.mem_univ _, ?_⟩
      obtain ⟨hh, hh'⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
      show A (Quotient.out (QuotientGroup.mk x⁻¹ : EffectiveModular ⧸ H))⁻¹ c₀ = c
      rw [hh', mul_inv_rev, inv_inv, A_mul]
      have : A (↑hh)⁻¹ c₀ = c₀ := (A_stab _).mp (H.inv_mem hh.2)
      rw [this]
      rw [show x = effectiveProjection (g₀⁻¹ * g) from rfl, A_proj]
      exact hcc
  have hint' : ∀ i : EffectiveModular ⧸ H,
      IntegrableOn (fun τ => f c₀ ((Quotient.out i : EffectiveModular)⁻¹ • τ)) ModularGroup.fdo := by
    intro i
    simp only [hψ]
    exact hint _
  rw [setIntegral_subgroupDomain_eq_sum H (integrableOn_subgroupDomain H hint')]
  simp only [hsum, hψ]
  exact integral_finset_sum _ fun i _ => hint _

variable {p N h}

lemma pair_tauHecke_left (b : Bool) (A B : VecFun N) :
    FiniteVectorPetersson.pair b (tauHecke p N h b A) B =
      ∫ τ in ModularGroup.fdo, ∑ c, cosetDensity p N h b c A B τ := by
  unfold FiniteVectorPetersson.pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [tauHecke, cosetDensity, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pair_tauHecke_right (b : Bool) (A B : VecFun N) :
    FiniteVectorPetersson.pair b A (tauHecke p N h b B) =
      ∫ τ in ModularGroup.fdo, ∑ c, cosetDensityStar p N h b c A B τ := by
  unfold FiniteVectorPetersson.pair
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [tauHecke, cosetDensityStar, star_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **EQ-T3 (`τ`-side self-adjointness of `𝒯_p`).**  For Weil vectors `A` (polynomial growth, continuous) and `B`
(rapid decay, continuous) of the same parity, `p ∤ 2N`, `p ≠ 2`: `⟨𝒯_p A, B⟩ = ⟨A, 𝒯_p B⟩`. -/
theorem tauHecke_selfAdjoint (hp2 : p ≠ 2) (b : Bool) (A B : VecFun N) (hA : IsWeil N b A) (hB : IsWeil N b B)
    (hAc : ∀ r, Continuous (A r)) (hBc : ∀ r, Continuous (B r))
    (hAg : ∀ r, PolyGrowth (A r)) (hBr : ∀ r, HalfPlaneRapidDecay.Rapid (B r)) :
    FiniteVectorPetersson.pair b (tauHecke p N h b A) B =
      FiniteVectorPetersson.pair b A (tauHecke p N h b B) := by
  rw [pair_tauHecke_left, pair_tauHecke_right]
  have e1 := integral_fdo_sum_coset p N h (fun c => cosetDensity p N h b c A B)
    (fun g c τ => cosetDensity_smul hA hB g c τ) (funext fun τ => cosetDensity_twist_zero b A B τ)
    (fun c => integrableOn_cosetDensity p N h b c hAc hBc hAg hBr) .dil (by simp)
  have e2 := integral_fdo_sum_coset p N h (fun c => cosetDensityStar p N h b c A B)
    (fun g c τ => cosetDensityStar_smul hA hB g c τ) (funext fun τ => cosetDensityStar_twist_zero b A B τ)
    (fun c => integrableOn_cosetDensityStar p N h b c hAc hBc hAg hBr) (.shift 0) (by simp)
  rw [e1, e2]
  haveI := Coset.stabEff_finiteIndex p N h (.dil : Coset p)
  -- change of variables `τ' = p² τ` and the adjugate identity
  have e3 : ∫ τ in subgroupDomain (Coset.stabEff p N h (.dil : Coset p)), cosetDensity p N h b .dil A B τ =
      ∫ τ in AffinePrimeKernelReindex.up p '' subgroupDomain (Coset.stabEff p N h (.dil : Coset p)),
        cosetDensityStar p N h b (.shift 0) A B τ := by
    rw [setIntegral_image_up]
    exact setIntegral_congr_fun (measurableSet_subgroupDomain _) fun τ _ =>
      cosetDensity_dil_eq_star_shift_zero hA hB τ
  rw [e3]
  refine (isFundamentalDomain_up_image p N h).setIntegral_eq (subgroupDomain_fundamental _) ?_
  rintro ⟨g, g₀, hg₀, rfl⟩ x
  have hx : (⟨effectiveProjection g₀, g₀, hg₀, rfl⟩ : Coset.stabEff p N h (.shift 0)) • x = g₀ • x := rfl
  rw [hx, cosetDensityStar_smul hA hB]
  have : Coset.act p N h g₀ (.shift 0) = .shift 0 := hg₀
  rw [this]

end DirichletWeylBound.POS.Equiv
