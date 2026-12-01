module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFSmallStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallMassScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalSmallMass
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Genuine small-y principal weight mass. The actual scalar lower-tail estimate
compensates the degree-eight weight and scalar strip length, retaining every Mellin scale. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀(c : ℝ),0≤c → ∀A : ℕ,∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀R : ℝ,2*R≤τ*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) →
    let L := PhysicalProfileDyadic.scales k
    let F := CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D
    (∫y in Icc (-(2*R)) (2*R),PrincipalContourMass.smallSlice L F c y)≤
      C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^13*
        (center q v.2 L)^(-3/2:ℝ)/T*(T^2/center q v.2 L)^(-(A:ℝ)) := by
  obtain ⟨τ,hτ,hb⟩ := CarrierRetainedCoreFSmallStrip.exists_bound hd hdD
  refine ⟨τ,hτ,?_⟩
  intro c hc A
  obtain ⟨Cm,hCm,hm⟩ := hb (fun _=>1-c) 8 (A+10)
  obtain ⟨Cp,hCp,hp⟩ := hb (fun _=>1+c) 8 (A+10)
  refine ⟨Cp+Cm,by positivity,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU R hR
  dsimp only
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let U := T^2/X
  let F := CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D
  let F₀ := CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
  let W (ρ : Fin 4→ℝ) (p : Space×ℝ) : ℝ := (1+‖verticalLine ρ p.1‖+|p.2|)^8*‖F₀ (verticalLine ρ p.1) p.2‖
  let P (ρ : Fin 4→ℝ) : ℝ := ∏i,L i^(ρ i)
  let G : Space×ℝ→ℝ := fun p=>AnisotropicPrincipalErrorIntegral.smallWeight L F c p.2 p.1
  have hLp : ∀i,0<L i := PhysicalProfileDyadic.scales_pos k
  have hXp : 0<X := center_pos q v.2 _ hLp
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hUp : 0<U := by dsimp [U];positivity
  obtain ⟨hip,hbp⟩ := hp χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  obtain ⟨him,hbm⟩ := hm χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  change Integrable (W (fun _=>1+c)) (volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U)))) at hip
  change Integrable (W (fun _=>1-c)) (volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U)))) at him
  have he (p : Space×ℝ) : G p=P (fun _=>1+c)*W (fun _=>1+c) p+P (fun _=>1-c)*W (fun _=>1-c) p := by
    dsimp [G,AnisotropicPrincipalErrorIntegral.smallWeight,F,CarrierPrincipalContourEnvelope.amplitude]
    rw [PrincipalWeightRegularity.weight_amplitude q L hLp,PrincipalWeightRegularity.weight_amplitude q L hLp]
    simp only [AnisotropicPrincipalEnvelope.weight,verticalLine,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    dsimp [P,W,F₀]
    ring
  have hiG : Integrable G (volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U)))) := by
    exact ((hip.const_mul (P (fun _=>1+c))).add (him.const_mul (P (fun _=>1-c)))).congr (Filter.Eventually.of_forall (fun p=>(he p).symm))
  have his : IntegrableOn (PrincipalContourMass.smallSlice L F c) (Icc (-(τ*U)) (τ*U)) := hiG.integral_prod_right
  have hsub : Icc (-(2*R)) (2*R)⊆Icc (-(τ*U)) (τ*U) := Icc_subset_Icc (by linarith) hR
  have hP (ρ : Fin 4→ℝ) : 0≤P ρ := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hLp i).le _)
  have hpm : P (fun _=>1-c)≤CompactMellinScaleEnvelope.scale L (1-c) (1+c) :=
    CompactMellinScaleEnvelope.product_le L hLp _ _ _ (fun _=>⟨le_rfl,by linarith⟩)
  have hpp : P (fun _=>1+c)≤CompactMellinScaleEnvelope.scale L (1-c) (1+c) :=
    CompactMellinScaleEnvelope.product_le L hLp _ _ _ (fun _=>⟨by linarith,le_rfl⟩)
  let E := ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^13*X^(-3/2:ℝ)/T*U^(-(A:ℝ))
  have hE : 0≤E := by dsimp [E];positivity
  have halg (C : ℝ) :
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^(8+5)*X^(-3/2:ℝ)*
        (T/X)*U^((8:ℝ)+1-((A+10:ℕ):ℝ))=C*E := by
    calc
      _ = (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^13*X^(-3/2:ℝ))*
          ((T/X)*U^((8:ℝ)+1-((A+10:ℕ):ℝ))) := by ring
      _ = (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^13*X^(-3/2:ℝ))*(U^(-(A:ℝ))/T) := by
        rw [PrincipalSmallMassScaling.identity hTp hXp A]
      _ = _ := by dsimp [E];ring
  have hbp' : (∫p : Space×ℝ,W (fun _=>1+c) p ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U))))≤Cp*E :=
    hbp.trans_eq (halg Cp)
  have hbm' : (∫p : Space×ℝ,W (fun _=>1-c) p ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U))))≤Cm*E :=
    hbm.trans_eq (halg Cm)
  calc
    _ ≤ ∫y in Icc (-(τ*U)) (τ*U),PrincipalContourMass.smallSlice L F c y :=
      setIntegral_mono_set his (Filter.Eventually.of_forall (fun y=>PrincipalContourMass.smallSlice_nonneg L hLp F c y)) (Filter.Eventually.of_forall (fun _ hy=>hsub hy))
    _ = ∫p : Space×ℝ,G p ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U))) := (integral_prod_symm _ hiG).symm
    _ = P (fun _=>1+c)*(∫p : Space×ℝ,W (fun _=>1+c) p ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U))))+
        P (fun _=>1-c)*(∫p : Space×ℝ,W (fun _=>1-c) p ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U)))) := by
      simp_rw [he]
      rw [integral_add (hip.const_mul _) (him.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ P (fun _=>1+c)*(Cp*E)+P (fun _=>1-c)*(Cm*E) :=
      add_le_add (mul_le_mul_of_nonneg_left hbp' (hP _)) (mul_le_mul_of_nonneg_left hbm' (hP _))
    _ ≤ CompactMellinScaleEnvelope.scale L (1-c) (1+c)*(Cp*E)+CompactMellinScaleEnvelope.scale L (1-c) (1+c)*(Cm*E) :=
      add_le_add (mul_le_mul_of_nonneg_right hpp (mul_nonneg hCp.le hE)) (mul_le_mul_of_nonneg_right hpm (mul_nonneg hCm.le hE))
    _ = _ := by dsimp [E,U,X,L];ring

end DirichletWeylBound.CarrierPrincipalSmallMass
