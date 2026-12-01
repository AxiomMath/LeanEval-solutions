module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicFullPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortParabolicTransition
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson

lemma loss_le {U Q θ : ℝ}(hU : 0≤U)(hQ : 1≤Q)(hθ : 0≤θ)(hbound : U≤Q^θ) :
    (1+U)^10≤2^10*Q^(10*θ) := by
  have hpow : 1≤Q^θ := Real.one_le_rpow hQ hθ
  have h := pow_le_pow_left₀ (by linarith : 0≤1+U) (by linarith : 1+U≤2*Q^θ) 10
  calc
    _ ≤ (2*Q^θ)^10 := h
    _ = 2^10*Q^(10*θ) := by
      rw [mul_pow,←Real.rpow_natCast (Q^θ) 10,←Real.rpow_mul (by linarith : 0≤Q)]
      congr 2
      norm_num
      ring

/-- The genuine original principal spectrum has an explicit fixed tenth-power transition loss. -/
theorem exists_bound {c ε : ℝ}(hc : 0<c)(hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ Q θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → 1≤Q → 0≤θ →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)≤Q^θ →
    let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff
    ‖AnisotropicPrincipalProfile.error χ (verticalSpectrum H (fun _=>1+c)) (fun _=>1+c)‖≤
      C*(q:ℝ)^ε*Δ^20*Q^(10*θ)*(∏i,(PhysicalProfileDyadic.scales k i)^(1+c))*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortParabolicFullPrincipal.exists_bound hc hε
  refine ⟨2^10*C,by positivity,?_⟩
  intro q hq hcube χ hχ T Δ σ Q θ M K v e k hT hΔ hDT hσ hQ hθ hk hU
  have hX := AdmissibleShortHGaussianNormalized.center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hT0 : 0<T := lt_of_lt_of_le (by positivity : (0:ℝ)<64*Real.pi) hT
  have hscales : 0≤∏i,(PhysicalProfileDyadic.scales k i)^(1+c) :=
    Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
  have hl := loss_le (by positivity : 0≤T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)) hQ hθ hU
  apply (hb hcube χ hχ T Δ σ M K v e k hT hΔ hDT hσ hk).trans
  calc
    _ ≤ C*(q:ℝ)^ε*Δ^20*(∏i,(PhysicalProfileDyadic.scales k i)^(1+c))*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
      (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*(2^10*Q^(10*θ)) := by
        apply mul_le_mul_of_nonneg_left hl
        positivity
    _ = _ := by ring

/-- The proved Delta^20 and tenth-power transition costs admit an explicit common loss budget. -/
lemma absorb_loss {T Q U ε θ η : ℝ}(hT : 1≤T)(hTQ : T≤Q)(hU : 0≤U)
    (hε : 0≤ε)(hθ : 0≤θ)(hbound : U≤Q^θ)(hloss : 20*ε+10*θ≤η) :
    (T^ε)^20*(1+U)^10≤2^10*Q^η := by
  have hQ : 1≤Q := hT.trans hTQ
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hT0 : 0≤T := zero_le_one.trans hT
  have hwidth : (T^ε)^20≤Q^(20*ε) := by
    calc
      _ ≤ (Q^ε)^20 := pow_le_pow_left₀ (Real.rpow_nonneg hT0 _) (Real.rpow_le_rpow hT0 hTQ hε) 20
      _ = Q^(20*ε) := by
        rw [←Real.rpow_natCast (Q^ε) 20,←Real.rpow_mul hQ0.le]
        congr 1
        norm_num
        ring
  calc
    _ ≤ Q^(20*ε)*(2^10*Q^(10*θ)) := mul_le_mul hwidth (loss_le hU hQ hθ hbound) (by positivity) (by positivity)
    _ = 2^10*Q^(20*ε+10*θ) := by rw [Real.rpow_add hQ0];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hloss) (by positivity)

end DirichletWeylBound.AdmissibleShortParabolicTransition
