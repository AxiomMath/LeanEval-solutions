module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierNonstationaryIBP
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallProductJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierLocalizedAmplitude

def localized (κ a : ℝ → ℂ) (R v : ℝ) : ℂ := κ (v/R)*a v

lemma smooth_localized {κ a : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (R : ℝ) :
    ContDiff ℝ ∞ (localized κ a R) := (hκ.comp (by fun_prop)).mul ha

lemma support_localized {κ : ℝ → ℂ} (hκ : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (a : ℝ → ℂ) {R : ℝ} (hR : 0<R) :
    Function.support (localized κ a R) ⊆ Icc (-2*R) (2*R) := by
  intro v hv
  have hz : κ (v/R)≠0 := by intro h;exact hv (by simp [localized,h])
  have h := hκ hz
  exact ⟨(le_div_iff₀ hR).mp h.1,(div_le_iff₀ hR).mp h.2⟩

lemma tsupport_localized {κ : ℝ → ℂ} (a : ℝ → ℂ) (R : ℝ) :
    tsupport (localized κ a R) ⊆ (fun v => v/R) ⁻¹' tsupport κ := by
  apply closure_minimal _ ((isClosed_tsupport κ).preimage (by fun_prop))
  intro v hv
  apply subset_closure
  intro hz
  exact hv (by simp [localized,hz])

/-- The genuine cutoff costs R^-j, explicitly combined with the actual amplitude seminorms. -/
lemma exists_jet_bound (n : ℕ) : ∃ L : ℝ, 0<L ∧
    ∀ (κ a : ℝ → ℂ), ContDiff ℝ ∞ κ → ContDiff ℝ ∞ a →
    ∀ R Δ A M : ℝ, 0<R → R≤1 → 0≤Δ → 0≤A → 0≤M →
    (∀ j≤n, ∀ u : ℝ, ‖iteratedDeriv j κ u‖≤A) →
    (∀ j≤n, ∀ v∈Icc (-2*R) (2*R), ‖iteratedDeriv j a v‖≤M*Δ^j) →
    ∀ j≤n, ∀ v∈Icc (-2*R) (2*R),
      ‖iteratedDeriv j (localized κ a R) v‖≤(L*A*M)*(Δ+1/R)^j := by
  obtain ⟨L,hL,hb⟩ := ShortSmallProductJets.exists_product_constant n
  refine ⟨L,hL,?_⟩
  intro κ a hκ ha R Δ A M hR hR1 hΔ hA hM hk hj j hjn v hv
  have hK : 1≤Δ+1/R := by
    have : 1≤1/R := (le_div_iff₀ hR).mpr (by simpa using hR1)
    linarith
  have hs : ContDiff ℝ ∞ (fun v => κ (v/R)) := hκ.comp (by fun_prop)
  have hcut (i : ℕ) (hi : i≤n) : ‖iteratedDeriv i (fun v => κ (v/R)) v‖≤A*(Δ+1/R)^i := by
    have he : (fun v : ℝ => κ (v/R))=(fun v => κ (R⁻¹*v)) := by funext v;congr 1;ring
    rw [he,iteratedDeriv_comp_const_smul (hκ.of_le (by simp)) R⁻¹,norm_smul,Real.norm_eq_abs,
      abs_pow,abs_of_pos (inv_pos.mpr hR)]
    calc
      _ ≤ (R⁻¹)^i*A := mul_le_mul_of_nonneg_left (hk i hi _) (by positivity)
      _ ≤ A*(Δ+1/R)^i := by rw [mul_comm];gcongr;simpa only [one_div] using le_add_of_nonneg_left hΔ
  have hamp (i : ℕ) (hi : i≤n) : ‖iteratedDeriv i a v‖≤M*(Δ+1/R)^i :=
    (hj i hi v hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hΔ (le_add_of_nonneg_right (by positivity)) i) hM)
  exact hb _ a hs ha v A M _ hA hM hK hcut hamp j hjn

/-- Compactly localized actual amplitudes have arbitrary-order nonstationary decay, with no
unproved transform bound among the hypotheses and all cutoff derivatives included. -/
theorem exists_bound (n : ℕ) (B : ℝ) : ∃ C : ℝ, 0<C ∧
    ∀ (κ a : ℝ → ℂ), ContDiff ℝ ∞ κ → ContDiff ℝ ∞ a →
    Function.support κ ⊆ Icc (-2:ℝ) 2 →
    ∀ R H σ ξ b Δ A M : ℝ, 0<R → R≤1 → 0<H → 0≤Δ → 0≤A → 0≤M →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    (∀ j≤n, ∀ u : ℝ, ‖iteratedDeriv j κ u‖≤A) →
    (∀ j≤n, ∀ v∈Icc (-2*R) (2*R), ‖iteratedDeriv j a v‖≤M*Δ^j) →
    ‖∫ v : ℝ, κ (v/R)*a v*CarrierResidualPhase.osc σ ξ b v‖≤
      C*A*M*R*((1+Δ*R)/(H*R))^n := by
  obtain ⟨C,hC,hb⟩ := CarrierNonstationaryIBP.exists_bound n B
  obtain ⟨L,hL,hj⟩ := exists_jet_bound n
  refine ⟨C*L*2^n,by positivity,?_⟩
  intro κ a hκ ha hs R H σ ξ b Δ A M hR hR1 hH hΔ hA hM hr hc hgap hk ham
  have h := hb (localized κ a R) (smooth_localized hκ ha R) R H σ ξ b (Δ+1/R) (L*A*M)
    hR hR1 hH (by positivity) (by positivity) hr hc (support_localized hs a hR)
    (fun v hv => hgap v (tsupport_localized a R hv))
    (hj κ a hκ ha R Δ A M hR hR1 hΔ hA hM hk ham)
  change ‖∫ v : ℝ, localized κ a R v*CarrierResidualPhase.osc σ ξ b v‖≤_
  apply h.trans
  have hnum : 1+(Δ+1/R)*R≤2*(1+Δ*R) := by
    have he : (1/R)*R=1 := div_mul_cancel₀ 1 hR.ne'
    nlinarith [mul_nonneg hΔ hR.le]
  calc
    _ ≤ C*(L*A*M)*R*(2*((1+Δ*R)/(H*R)))^n := by
      gcongr
      exact (div_le_div_of_nonneg_right hnum (mul_pos hH hR).le).trans_eq (by ring)
    _ = _ := by rw [mul_pow];ring

end DirichletWeylBound.CarrierLocalizedAmplitude
