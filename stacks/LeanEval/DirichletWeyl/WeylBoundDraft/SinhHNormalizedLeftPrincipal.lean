module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhLeftPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHScaleBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHNormalizedLeftPrincipal
open ProductMellin PhysicalProfileDyadic HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart
open AdmissibleShortSinhPrincipalTerms

lemma coefficient_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ b K : ℝ){r R : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ : ℝ)
    (hn : ¬SinhHSupportGeometry.active σ v.2 e (scales k) r) :
    coefficient χ T Δ R r K M v e k σ b=0 := by
  obtain ⟨_,hf⟩ := SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family
    (AdmissibleShortHFullFamily.cutoffs q T M,k) (PositiveIntervalCutoff.cutoff (1/K) K)
    χ 0 0 0 σ (-1) T Δ b (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
    (Real.log (center q v.2 (scales k)*r)) (phaseScale q v.2 e (scales k) σ)
    (phaseScale q v.2 e (scales k) σ/r^2) hr hr1 hR
    (shellParameters σ v.2 e (scales k) r) (by
      rintro ⟨z,hz,ha,_⟩
      exact hn ⟨z,hz,ha⟩)
  exact funext (fun z=>funext (hf z))

/-- Actual original left principal, with the entire original harmonic amplitude.
The fixed K is shared with the exact principal decomposition. -/
theorem exists_bound (K : ℝ)(hK : 1≤K)(ε B : ℝ)(hε : 0<ε)(hε2 : ε<1/2)
    (hB : 1≤B)(N : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ b r R : ℝ,∀M : ℕ,
      ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : Index 4,
      64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      T/(64*Real.pi)≤center q v.2 (scales k) → center q v.2 (scales k)≤16*T →
      ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)*
        left χ T Δ R r K M v e k σ b (1/2-ε) (B*(T*r))‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(21*ε) := by
  obtain ⟨C₁,R₀,hC₁,hR₀,h₁⟩ := AdmissibleShortSinhLeftPrincipal.exists_bound K hK (1/2-ε) ε B
    (by linarith only [hε2]) (by linarith only [hε]) hε (by linarith only [hε2]) hB N
  obtain ⟨C₂,hC₂,h₂⟩ := SinhHScaleBounds.exists_bound ε hε.le N
  refine ⟨C₁*C₂,R₀,by positivity,hR₀,?_⟩
  intro q _ hq χ hχ T Δ σ b r R M v e k hT hσ hΔ hDT hbt hr hr1 hR hv hXlo hXhi
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hprod : 0≤∏i,scales k i^(1/2+ε) :=
    Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
  by_cases ha : SinhHSupportGeometry.active σ v.2 e (scales k) r
  · have hb := h₁ hq χ hχ T Δ σ b r R M v e k hσ hΔ hDT hbt hr hr1 hR hXlo hXhi
    have hn := h₂ q χ T Δ σ r v e k hT (by linarith only [hΔ]) hσ hr hr1 hv ha hXlo
    have hpow : (q:ℝ)^((1/2-ε)+ε)≤(q:ℝ)^(3/2+ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le) (by linarith only [hε])
    have heq : (1:ℝ)-(1/2-ε)=1/2+ε := by ring
    rw [heq] at hb
    rw [norm_mul]
    calc
      _ ≤ ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*
        (C₁*r*(Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/
        (1+Δ*r/2)^N*(T*r)^ε*(∏i,scales k i^(1/2+ε))*(q:ℝ)^((1/2-ε)+ε)) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ C₁*(‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*r*
        (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/(1+Δ*r/2)^N*(T*r)^ε*
        (∏i,scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε)) := by
          calc
            _ ≤ ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*
              (C₁*r*(Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/
                (1+Δ*r/2)^N*(T*r)^ε*(∏i,scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε)) := by
                  gcongr
            _ = _ := by ring
      _ ≤ C₁*(C₂*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(21*ε)) :=
        mul_le_mul_of_nonneg_left hn hC₁.le
      _ = _ := by ring
  · have hz := coefficient_zero χ T Δ b K (R:=R) hr hr1 (by linarith only [hR₀,hR]) M v e k σ ha
    have hl : left χ T Δ R r K M v e k σ b (1/2-ε) (B*(T*r))=0 := by
      rw [left,AdmissibleShortSinhPrincipalTerms.amplitude,hz,PhysicalPrincipalZero.amplitude,PhysicalPrincipalZero.principal]
    rw [hl,mul_zero,norm_zero]
    positivity

end DirichletWeylBound.SinhHNormalizedLeftPrincipal
