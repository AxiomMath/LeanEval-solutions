module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellJointAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.ParametricCarrierIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierShellJointIBP
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart

/-- Actual Gaussian shell IBP before logarithmic differentiation. The full H*r denominator survives. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P){A : Set (Fin 3→ℝ)}(hA : IsCompact A)
    {ψ κ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)(hκ : ContDiff ℝ ∞ κ)(hκs : Function.support κ⊆Icc (-2:ℝ) 2)
    (n k j l m : ℕ)(B : ℝ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀r H σ s T Δ b u r₁ r₂ x W : ℝ,∀a : Fin 3→ℝ,
    0<r → r≤1 → 0<H → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    |4*Real.pi*σ*x*r/H|≤B → |-2*b/H|≤B → 0≤W →
    (∀v∈Icc (-2:ℝ) 2,|x| *CoshResidualPhase.shape (r*v)≤W) →
    (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) →
    (∀z∈F.supportSet,∀v∈tsupport κ,
      H/2≤|CarrierResidualPhase.slope σ (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) b (r*v)|) →
    ∀z∈F.supportSet,
    ‖iteratedFDeriv ℝ k (fun z=>∫v : ℝ,Complex.exp (I*(CarrierJointPhase.phase σ x b r (z,v):ℂ))*
      CarrierShellJointAmplitude.amplitude χ j l m (F.value α) ψ κ r σ s T Δ b u r₁ r₂ a (z,v)) z‖≤
      C*Δ^(n+k)*(Real.exp u)^(-3/2:ℝ)*(1+W)^k/(H*r)^n := by
  obtain ⟨D,hD,hd⟩ := CarrierJointReciprocal.exists_bound F.compact (n+k) B
  obtain ⟨E,hE,he⟩ := CarrierShellJointAmplitude.exists_bound F hA hψ hκ (n+k) j l m
  obtain ⟨J,hJ,hj⟩ := CarrierJointPhase.exists_bound F.compact k
  have hD0 : 0≤D := by linarith
  let K := ParametricCarrierIntegral.jetConstant n k D
  have hK : 0≤K := ParametricCarrierIntegral.jetConstant_nonneg n k hD0
  refine ⟨4*(K+1)*E*J,by positivity,?_⟩
  intro α q χ r H σ s T Δ b u r₁ r₂ x W a hr hr1 hH hσ hs hΔ hDT hbt hcoef hconst hW hshape hpar hgap z hz
  let φ := CarrierJointPhase.phase σ x b r
  let w := CarrierJointReciprocal.coefficient r (4*Real.pi*σ*x*r/H) (-2*b/H)
  let amp := CarrierShellJointAmplitude.amplitude χ j l m (F.value α) ψ κ r σ s T Δ b u r₁ r₂ a
  have hφ := CarrierJointPhase.smooth σ x b r
  have hw := CarrierJointReciprocal.smooth r (4*Real.pi*σ*x*r/H) (-2*b/H)
  have ha := CarrierShellJointAmplitude.smooth χ j l m (F.smooth α) hψ hκ r σ hs hΔ (by nlinarith) hbt.le u r₁ r₂ a
  have hsupport : tsupport amp⊆F.supportSet×ˢIcc (-2:ℝ) 2 :=
    CarrierShellJointAmplitude.support χ j l m ψ F.compact.isClosed (F.support α) hκs r σ s T Δ b u r₁ r₂ a
  have hid (z : Space)(v : ℝ)(hv : v∈tsupport (fun v=>amp (z,v))) :
      w (z,v)*((deriv (fun v=>φ (z,v)) v:ℝ):ℂ)=(H*r:ℝ) := by
    have hslice : tsupport (fun v=>amp (z,v))⊆(fun v=>(z,v)) ⁻¹' tsupport amp := by
      apply closure_minimal _ ((isClosed_tsupport amp).preimage (by fun_prop))
      intro v hv
      exact subset_closure hv
    have hz := (hsupport (hslice hv)).1
    have hvκ : v∈tsupport κ := by
      apply closure_minimal (s:=Function.support (fun v=>amp (z,v))) _ (isClosed_tsupport κ) hv
      intro v hv
      exact subset_closure (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).2
    exact CarrierJointPhase.reciprocal_identity hH σ x b r (z,v) (hgap z hz v hvκ)
  have har : |r|≤1 := by rw [abs_of_pos hr];exact hr1
  have hphase (v : ℝ)(hv : v∈Icc (-2:ℝ) 2)(i : ℕ)(hi : i≤k) :
      ‖iteratedFDeriv ℝ i (fun z=>Complex.exp (I*(1:ℂ)*(φ (z,v):ℂ))) z‖≤J*(1+W)^k := by
    simp only [mul_one]
    apply (hj σ x b r v hσ i hi z hz).trans
    have hsh := CoshResidualPhase.shape_nonneg (r*v)
    apply mul_le_mul_of_nonneg_left _ hJ.le
    exact (pow_le_pow_left₀ (by positivity) (by linarith [hshape v hv]) i).trans
      (pow_le_pow_right₀ (by linarith : 1≤1+W) hi)
  have hb := ParametricCarrierIntegral.norm_jet_le n k 1 (H*r) hφ hw ha F.compact hsupport hid
    (by positivity : 1*(H*r)≠0) hD0
    (by positivity : 0≤E*Δ^(n+k)*(Real.exp u)^(-3/2:ℝ))
    (by positivity : 0≤J*(1+W)^k) z
    (fun v hv i hi=>hd r _ _ har hcoef hconst i hi z hz v (abs_le.mpr hv))
    (fun v hv i hi=>he α χ r σ s T Δ b u r₁ r₂ a har hσ hs hΔ hDT hbt hpar i hi (z,v) hz (abs_le.mpr hv)) hphase
  simp only [ParametricCarrierIntegral.integrand,ParametricCarrierIBP.jet,Complex.ofReal_one,mul_one,one_mul,abs_of_pos (mul_pos hH hr)] at hb
  change ‖iteratedFDeriv ℝ k (fun z=>∫v : ℝ,Complex.exp (I*(φ (z,v):ℂ))*amp (z,v)) z‖≤_ at hb
  apply hb.trans
  change 4*K*(J*(1+W)^k)*(E*Δ^(n+k)*(Real.exp u)^(-3/2:ℝ))/(H*r)^n≤_
  calc
    _ = K*(4*E*J*(Δ^(n+k)*(Real.exp u)^(-3/2:ℝ)*(1+W)^k/(H*r)^n)) := by ring
    _ ≤ (K+1)*(4*E*J*(Δ^(n+k)*(Real.exp u)^(-3/2:ℝ)*(1+W)^k/(H*r)^n)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CarrierShellJointIBP
