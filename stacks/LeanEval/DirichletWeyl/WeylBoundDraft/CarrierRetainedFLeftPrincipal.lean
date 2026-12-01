module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedFEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierRetainedFLeftPrincipal
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Literal one-carrier finite-y principal term. The original amplitude is already inside F,
and the original character argument is phaseScale/U, not a substitute q-phase. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D c B : ℝ) : ℂ :=
  PhysicalPrincipalIntegral.left χ (PhysicalProfileDyadic.scales k)
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D) c
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
    (B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))

/-- Genuine radial degree-two mass domination for the actual F on |y|<=B U.
The resulting principal mean preserves its actual q^(c+epsilon) factor and U length. -/
theorem exists_bound (c ε B : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1)
    (hB : 1≤B) {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
        (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
      ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
      ‖term χ T Δ M v e k σ b d D c B‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (∏i,PhysicalProfileDyadic.scales k i^(1-c))*(q:ℝ)^(c+ε)*
        (T^2/center q v.2 (PhysicalProfileDyadic.scales k))^(1+ε) := by
  obtain ⟨Cp,hCp,hp⟩ := PhysicalPrincipalIntegral.exists_bound c ε hc hc2 hε hε1
  obtain ⟨Ce,hCe,he⟩ := CarrierRetainedFEnvelope.exists_bound hd hdD (fun _=>1-c)
  obtain ⟨J,hJ,hJb⟩ := AnisotropicRadialEnvelope.exists_mass
  have hB0 : 0<B := by linarith
  refine ⟨Cp*J*Ce*B^(1+ε),by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hb hk hθ hU
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hD0 : 0<Δ := by linarith
  obtain ⟨_,_,hU1,_⟩ := CarrierSelectedCoreF.parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  rw [Real.exp_log hX] at hU1
  have hU0 : 0<T^2/center q v.2 (PhysicalProfileDyadic.scales k) := by positivity
  have hY : 1≤B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) :=
    one_le_mul_of_one_le_of_one_le hB hU1
  obtain ⟨hF,henv⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hb hk hθ hU
  let E : ℝ := Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
    Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T
  have hE : 0≤E := by dsimp [E];positivity
  obtain ⟨hi,hm⟩ := hJb E hE
  have hf (t : Space) (y : ℝ) :
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
        (verticalLine (fun _=>1-c) t) y‖≤AnisotropicRadialEnvelope.envelope E t := by
    apply (AnisotropicRadialEnvelope.tail_bound henv t y).trans
    apply div_le_self (AnisotropicRadialEnvelope.nonneg hE t)
    apply one_le_pow₀
    have hh : 0≤|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) := by positivity
    linarith
  have h := hp q hq χ hχ (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k)
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D) hF
    (AnisotropicRadialEnvelope.envelope E) (AnisotropicRadialEnvelope.nonneg hE) (J*E)
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
    (B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) hY hi hm (fun t y _=>hf t y)
  rw [Real.mul_rpow hB0.le hU0.le] at h
  exact h.trans_eq (by dsimp [E];ring)

end DirichletWeylBound.CarrierRetainedFLeftPrincipal
