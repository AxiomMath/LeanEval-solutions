module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Two.TwistShift
public import Mathlib.NumberTheory.MulChar.Lemmas
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistGaussSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.POS.Two.TwistShift
open UpperHalfPlane CongruenceSubgroup MeasureTheory HyperbolicQuotient EffectiveNebentypus KloostermanCosets
open scoped MatrixGroups

variable {q : ℕ} [NeZero q]

/-- A `Γ₀(N)`-invariant function is `1`-periodic. -/
lemma period_int_of_gamma0 {N : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 N, ∀ z, F (γ • z) = F z)
    (n : ℤ) (z : ℍ) : F ((n : ℝ) +ᵥ z) = F z := by
  have hT : (ModularGroup.T ^ n) ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have : (ModularGroup.T ^ n).1 1 0 = 0 := by
      rw [ModularGroup.coe_T_zpow]; simp
    simp [this]
  rw [← modular_T_zpow_smul]
  exact hF _ hT z

lemma lift_translation_of_period {F : ℍ → ℂ} (hper : ∀ (n : ℤ) (z : ℍ), F ((n : ℝ) +ᵥ z) = F z)
    (a : ℤ) (b : ZMod q) (hab : (a : ZMod q) = b) (z : ℍ) :
    F (((a : ℝ) / (q : ℝ)) +ᵥ z) = F (((b.val : ℝ) / (q : ℝ)) +ᵥ z) := by
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_iff q a b).mp hab
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have he : (a : ℝ) / (q : ℝ) = (l : ℝ) + (b.val : ℝ) / (q : ℝ) := by
    rw [hl]; push_cast; field_simp; ring
  rw [he, add_vadd, hper]

lemma star_char_inv (χ : DirichletCharacter ℂ q) (a : ZMod q) : star (χ⁻¹ a) = χ a := by
  rw [MulChar.star_apply', inv_inv]

lemma inv_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
    ← DirichletCharacter.isPrimitive_def]

/-- The pointwise vanishing of the "adjoint twist". -/
lemma pointwise_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {F : ℍ → ℂ}
    (hper : ∀ (n : ℤ) (z : ℍ), F ((n : ℝ) +ᵥ z) = F z)
    (h : GaussTwist.apply χ⁻¹ F = 0) (z : ℍ) :
    ∑ a : ZMod q, star (χ⁻¹ a) * F (((((-(a.val : ℤ)) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z) = 0 := by
  have hτ := GaussTwist.tau_inverse_ne_zero χ⁻¹ (inv_isPrimitive hχ)
  have h0 := congrFun h z
  simp only [GaussTwist.apply, GaussTwist.sum, Pi.zero_apply, inv_inv] at h0
  have hS : ∑ a : ZMod q, χ a * F (((a.val : ℝ) / (q : ℝ)) +ᵥ z) = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (inv_eq_zero.mp h1) (by simpa using hτ)
    · exact h1
  have e1 : ∀ a : ZMod q, star (χ⁻¹ a) * F (((((-(a.val : ℤ)) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z) =
      (fun b : ZMod q => χ (-b) * F (((b.val : ℝ) / (q : ℝ)) +ᵥ z)) (-a) := by
    intro a
    simp only [star_char_inv, neg_neg]
    rw [lift_translation_of_period hper (-(a.val : ℤ)) (-a) (by simp) z]
  set φ : ZMod q → ℂ := fun b => χ (-b) * F (((b.val : ℝ) / (q : ℝ)) +ᵥ z) with hφ
  have e2 : (∑ a : ZMod q, star (χ⁻¹ a) * F (((((-(a.val : ℤ)) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z)) =
      ∑ a : ZMod q, φ (-a) := Finset.sum_congr rfl fun a _ => e1 a
  have e3 : (∑ a : ZMod q, φ (-a)) = ∑ b : ZMod q, φ b := Equiv.sum_comp (Equiv.neg (ZMod q)) φ
  rw [e2, e3]
  have : ∀ b : ZMod q, χ (-b) * F (((b.val : ℝ) / (q : ℝ)) +ᵥ z) =
      χ (-1) * (χ b * F (((b.val : ℝ) / (q : ℝ)) +ᵥ z)) := by
    intro b; rw [← neg_one_mul b, map_mul]; ring
  simp_rw [hφ, this, ← Finset.mul_sum, hS, mul_zero]

lemma eff_inv {N : ℕ} {k : ℍ → ℂ} (hk : ∀ γ ∈ Gamma0 N, ∀ z, k (γ • z) = k z) :
    ∀ g : effectiveGamma0 N, ∀ z, k (g • z) = k z := by
  rintro ⟨g, hg⟩ z
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  exact hk γ hγ z

lemma continuous_vadd_real (s : ℝ) : Continuous fun z : ℍ => s +ᵥ z := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_
  simp only [Function.comp_def, coe_vadd]
  exact continuous_const.add UpperHalfPlane.continuous_coe

lemma continuous_apply_gauss (χ : DirichletCharacter ℂ q) {f : ℍ → ℂ} (hf : Continuous f) :
    Continuous (GaussTwist.apply χ f) := by
  unfold GaussTwist.apply GaussTwist.sum
  refine continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_const.mul ?_)
  exact hf.comp (continuous_vadd_real _)

/-- **Key vanishing of the Petersson pairing** (abstract form of twist adjointness). -/
theorem key_integral_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (f F : ℍ → ℂ)
    (hf : Continuous f) (hF : Continuous F)
    (hfa : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = character χ g * f z)
    (hFi : ∀ γ ∈ Gamma0 (q * q), ∀ z, F (γ • z) = F z)
    (hTi : ∀ γ ∈ Gamma0 (q * q), ∀ z, GaussTwist.apply χ f (γ • z) = GaussTwist.apply χ f z)
    (hf2 : IntegrableOn (fun z => ‖f z‖ ^ 2) (gamma0Domain q))
    (hF2 : IntegrableOn (fun z => ‖F z‖ ^ 2) (gamma0Domain (q * q)))
    (hT2 : IntegrableOn (fun z => ‖GaussTwist.apply χ f z‖ ^ 2) (gamma0Domain (q * q)))
    (h : GaussTwist.apply χ⁻¹ F = 0) :
    ∫ z in gamma0Domain (q * q), star (GaussTwist.apply χ f z) * F z = 0 := by
  classical
  have hTc := continuous_apply_gauss χ hf
  have hL2 : Leff q ≤ effectiveGamma0 (q * q) := Leff_le_gamma0 _ (fun g hg => Lset_le_Gamma0_sq hg)
  have hLq : Leff q ≤ effectiveGamma0 q := Leff_le_gamma0 _ (fun g hg => Lset_le_Gamma0 hg)
  haveI := Leff_subgroupOf_finiteIndex (effectiveGamma0 (q * q)) hL2
  haveI := Leff_subgroupOf_finiteIndex (effectiveGamma0 q) hLq
  set G : ℍ → ℂ := fun z => star (GaussTwist.apply χ f z) * F z with hG
  have hGinv : ∀ g : effectiveGamma0 (q * q), ∀ z, G (g • z) = G z := by
    refine eff_inv fun γ hγ z => ?_
    simp only [hG, hTi γ hγ, hFi γ hγ]
  have hGint : IntegrableOn G (gamma0Domain (q * q)) := by
    refine Integrable.mono' (hT2.add hF2) ((hTc.star.mul hF).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hG, norm_mul, norm_star, Pi.add_apply]
    nlinarith [sq_nonneg (‖GaussTwist.apply χ f z‖ - ‖F z‖), norm_nonneg (GaussTwist.apply χ f z),
      norm_nonneg (F z)]
  have hscale := FiniteIndexDomainIntegral.integral_subgroup (effectiveGamma0 (q * q)) (Leff q) hL2 G
    hGinv hGint
  have hzero : ∫ z in subgroupDomain (Leff q), G z = 0 := by
    have Iv1 : ∀ γ ∈ Lset q, ∀ z, f (γ • z) = f z := by
      intro γ hγ z
      have hγ0 : γ ∈ Gamma0 q := Lset_le_Gamma0 hγ
      have := hfa (gamma0Projection q ⟨γ, hγ0⟩) z
      rw [gamma0Projection_smul, character_projection, nebentypus_apply] at this
      simpa [Lset_d_one hγ] using this
    have Iv2 : ∀ γ ∈ Lset q, ∀ z, F (γ • z) = F z := fun γ hγ z => hFi γ (Lset_le_Gamma0_sq hγ) z
    have Iv3 : ∀ γ ∈ Lset q, ∀ (m : ℤ) (z : ℍ),
        f (((m : ℝ) / (q : ℝ)) +ᵥ (γ • z)) = f (((m : ℝ) / (q : ℝ)) +ᵥ z) := by
      intro γ hγ m z
      obtain ⟨γ', hγ', e⟩ := exists_conj hγ m
      rw [← e z]; exact Iv1 γ' hγ' _
    have Iv4 : ∀ γ ∈ Lset q, ∀ (m : ℤ) (z : ℍ),
        F (((m : ℝ) / (q : ℝ)) +ᵥ (γ • z)) = F (((m : ℝ) / (q : ℝ)) +ᵥ z) := by
      intro γ hγ m z
      obtain ⟨γ', hγ', e⟩ := exists_conj hγ m
      rw [← e z]; exact Iv2 γ' hγ' _
    -- the two families
    set hh : ZMod q → ℍ → ℂ := fun a z =>
      star (f ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z)) * F z with hhh
    set gg : ZMod q → ℍ → ℂ := fun a z =>
      star (f z) * F ((((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z) with hgg
    set c : ZMod q → ℂ := fun a => star ((GaussTwist.tau χ⁻¹)⁻¹) * star (χ⁻¹ a) with hc
    have hshift : ∀ a z, gg a ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z) = hh a z := by
      intro a z
      simp only [hgg, hhh, vadd_vadd]
      have : (((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) + (((a.val : ℤ) : ℝ) / (q : ℝ)) = 0 := by
        push_cast; ring
      rw [this, zero_vadd]
    have hGsum : ∀ z, G z = ∑ a : ZMod q, c a * hh a z := by
      intro z
      simp only [hG, hc, hhh, GaussTwist.apply, GaussTwist.sum, star_mul', star_sum, Finset.mul_sum,
        Finset.sum_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hggInv : ∀ a, ∀ γ ∈ Lset q, ∀ z, gg a (γ • z) = gg a z := by
      intro a γ hγ z
      simp only [hgg, Iv1 γ hγ, Iv4 γ hγ]
    have hhhInv : ∀ a, ∀ γ ∈ Lset q, ∀ z, hh a (γ • z) = hh a z := by
      intro a γ hγ z
      simp only [hhh, Iv2 γ hγ, Iv3 γ hγ]
    -- integrability on the `Leff` domain
    have hfL : IntegrableOn (fun z => (((‖f z‖ ^ 2 : ℝ)) : ℂ)) (subgroupDomain (Leff q)) := by
      refine integrableOn_subgroupDomain_of_le (effectiveGamma0 q) (Leff q) hLq _ ?_ hf2.ofReal
      intro g z
      simp only [hfa g z, norm_mul, norm_character, one_mul]
    have hFL : IntegrableOn (fun z => (((‖F z‖ ^ 2 : ℝ)) : ℂ)) (subgroupDomain (Leff q)) := by
      refine integrableOn_subgroupDomain_of_le (effectiveGamma0 (q * q)) (Leff q) hL2 _ ?_ hF2.ofReal
      exact eff_inv (k := fun z => (((‖F z‖ ^ 2 : ℝ)) : ℂ)) (fun γ hγ z => by simp only [hFi γ hγ])
    have hfS : ∀ a : ZMod q, IntegrableOn
        (fun z => (((‖f ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z)‖ ^ 2 : ℝ)) : ℂ)) (subgroupDomain (Leff q)) := by
      intro a
      exact (Leff_translate (a.val : ℤ) (fun z => (((‖f z‖ ^ 2 : ℝ)) : ℂ))
        (fun γ hγ z => by simp only [Iv1 γ hγ])).1.mpr hfL
    have hint : ∀ a, IntegrableOn (hh a) (subgroupDomain (Leff q)) := by
      intro a
      have h1 : Integrable (fun z => ‖f ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z)‖ ^ 2)
          (volume.restrict (subgroupDomain (Leff q))) := (hfS a).re.congr (Filter.Eventually.of_forall fun z => Complex.ofReal_re _)
      have h2 : Integrable (fun z => ‖F z‖ ^ 2) (volume.restrict (subgroupDomain (Leff q))) := (hFL.re.congr (Filter.Eventually.of_forall fun z => Complex.ofReal_re _))
      refine Integrable.mono' (h1.add h2) ?_ ?_
      · exact ((hf.comp (continuous_vadd_real _)).star.mul hF).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun z => ?_
        simp only [hhh, norm_mul, norm_star, Pi.add_apply]
        nlinarith [sq_nonneg (‖f ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z)‖ - ‖F z‖), norm_nonneg (F z),
          norm_nonneg (f ((((a.val : ℤ) : ℝ) / (q : ℝ)) +ᵥ z))]
    have hintg : ∀ a, IntegrableOn (gg a) (subgroupDomain (Leff q)) := by
      intro a
      have := (Leff_translate (a.val : ℤ) (gg a) (hggInv a)).1
      simp only [hshift] at this
      exact this.mp (hint a)
    have hEq : ∀ a, ∫ z in subgroupDomain (Leff q), hh a z = ∫ z in subgroupDomain (Leff q), gg a z := by
      intro a
      have := (Leff_translate (a.val : ℤ) (gg a) (hggInv a)).2
      simp only [hshift] at this
      exact this
    have hpt : ∀ z, ∑ a : ZMod q, c a * gg a z = 0 := by
      intro z
      have h1 := pointwise_zero χ hχ (fun n z => period_int_of_gamma0 hFi n z) h z
      simp only [hc, hgg]
      calc ∑ a : ZMod q, star ((GaussTwist.tau χ⁻¹)⁻¹) * star (χ⁻¹ a) * (star (f z) *
            F ((((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z))
          = star ((GaussTwist.tau χ⁻¹)⁻¹) * star (f z) * ∑ a : ZMod q, star (χ⁻¹ a) *
            F ((((-(a.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) +ᵥ z) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [h1, mul_zero]
    calc ∫ z in subgroupDomain (Leff q), G z
        = ∫ z in subgroupDomain (Leff q), ∑ a : ZMod q, c a * hh a z := by
          exact integral_congr_ae (Filter.Eventually.of_forall hGsum)
      _ = ∑ a : ZMod q, c a * ∫ z in subgroupDomain (Leff q), hh a z := by
          rw [integral_finset_sum _ fun a _ => (hint a).const_mul (c a)]
          exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      _ = ∑ a : ZMod q, c a * ∫ z in subgroupDomain (Leff q), gg a z := by
          exact Finset.sum_congr rfl fun a _ => by rw [hEq a]
      _ = ∫ z in subgroupDomain (Leff q), ∑ a : ZMod q, c a * gg a z := by
          rw [integral_finset_sum _ fun a _ => (hintg a).const_mul (c a)]
          exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
      _ = 0 := by simp only [hpt, integral_zero]
  change (∫ z in subgroupDomain (Leff q), G z) =
    (((Leff q).relIndex (effectiveGamma0 (q * q)) : ℕ) : ℂ) * ∫ z in subgroupDomain (effectiveGamma0 (q * q)), G z
    at hscale
  rw [hzero] at hscale
  have hne : (((Leff q).relIndex (effectiveGamma0 (q * q)) : ℕ) : ℂ) ≠ 0 := by
    have : ((Leff q).subgroupOf (effectiveGamma0 (q * q))).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    exact_mod_cast this
  exact (mul_eq_zero.mp hscale.symm).resolve_left hne

end DirichletWeylBound.POS.Two.TwistShift
