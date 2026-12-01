module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalWeightRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPrincipalSmallMass
open ProductMellin AnisotropicHMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- The true two-endpoint small-y principal mass of the original sinh coefficient,
with physical residual character and all Mellin scales, has arbitrary inverse-(Tr) saving. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(c : ℝ)(hc : 0≤c)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ Z : ℝ,2*K*Z≤T*r →
      let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
      IntegrableOn (PrincipalContourMass.smallSlice L G c) (Icc (-(2*Z)) (2*Z)) ∧
      (∫y in Icc (-(2*Z)) (2*Z),PrincipalContourMass.smallSlice L G c y)≤
        C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*B*r*(Real.exp u)^(-3/2:ℝ)/
          (1+Δ*r/2)^M/Real.sqrt U/(T*r)^A := by
  obtain ⟨Km,hKm,hm⟩ := SinhShellOffResonantMass.exists_bound F (fun _=>1-c) hu
  obtain ⟨Kp,hKp,hp⟩ := SinhShellOffResonantMass.exists_bound F (fun _=>1+c) hu
  let K := max Km Kp
  have hK : 1≤K := hKm.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro M A j l m
  obtain ⟨Cm,hCm,hm⟩ := hm M 8 A j l m
  obtain ⟨Cp,hCp,hp⟩ := hp M 8 A j l m
  refine ⟨Cp+Cm,by positivity,?_⟩
  intro η hη hsupp B hB hj p q iq χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ Z hZ
  dsimp only
  let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
  let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
  let S := Icc (-(2*Z)) (2*Z)
  have hoff (k : ℝ)(hk : k≤K)(y : ℝ)(hy : y∈S) : k*|y|≤T*r := by
    calc
      k*|y| ≤ K*|y| := mul_le_mul_of_nonneg_right hk (abs_nonneg y)
      _ ≤ K*(2*Z) := mul_le_mul_of_nonneg_left (abs_le.mpr hy) (by linarith only [hK])
      _ = 2*K*Z := by ring
      _ ≤ T*r := hZ
  obtain ⟨hip,hbp⟩ := hp η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU
    S measurableSet_Icc (fun y hy=>Or.inl (hoff Kp (le_max_right _ _) y hy))
  obtain ⟨him,hbm⟩ := hm η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU
    S measurableSet_Icc (fun y hy=>Or.inl (hoff Km (le_max_left _ _) y hy))
  let W (ρ : Fin 4→ℝ)(z : Space×ℝ) : ℝ := (1+‖verticalLine ρ z.1‖+|z.2|)^8*‖E (verticalLine ρ z.1) z.2‖
  let P (ρ : Fin 4→ℝ) : ℝ := ∏i,L i^(ρ i)
  let H : Space×ℝ→ℝ := fun z=>AnisotropicPrincipalErrorIntegral.smallWeight L G c z.2 z.1
  have he (z : Space×ℝ) : H z=P (fun _=>1+c)*W (fun _=>1+c) z+P (fun _=>1-c)*W (fun _=>1-c) z := by
    dsimp [H,AnisotropicPrincipalErrorIntegral.smallWeight,G]
    rw [PrincipalWeightRegularity.weight_amplitude q L hL,PrincipalWeightRegularity.weight_amplitude q L hL]
    simp only [AnisotropicPrincipalEnvelope.weight,verticalLine,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    dsimp [P,W];ring
  have hiH : Integrable H (volume.prod (volume.restrict S)) :=
    ((hip.const_mul (P (fun _=>1+c))).add (him.const_mul (P (fun _=>1-c)))).congr
      (Filter.Eventually.of_forall (fun z=>(he z).symm))
  have hP (ρ : Fin 4→ℝ) : 0≤P ρ := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
  have hpm : P (fun _=>1-c)≤CompactMellinScaleEnvelope.scale L (1-c) (1+c) :=
    CompactMellinScaleEnvelope.product_le L hL _ _ _ (fun _=>⟨le_rfl,by linarith⟩)
  have hpp : P (fun _=>1+c)≤CompactMellinScaleEnvelope.scale L (1-c) (1+c) :=
    CompactMellinScaleEnvelope.product_le L hL _ _ _ (fun _=>⟨by linarith,le_rfl⟩)
  let D := B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/(T*r)^A
  have hD : 0≤D := by dsimp [D];positivity
  have hbp' : (∫z : Space×ℝ,W (fun _=>1+c) z ∂volume.prod (volume.restrict S))≤Cp*D :=
    hbp.trans_eq (by dsimp [D];ring)
  have hbm' : (∫z : Space×ℝ,W (fun _=>1-c) z ∂volume.prod (volume.restrict S))≤Cm*D :=
    hbm.trans_eq (by dsimp [D];ring)
  refine ⟨hiH.integral_prod_right,?_⟩
  calc
    _ = ∫z : Space×ℝ,H z ∂volume.prod (volume.restrict S) := (integral_prod_symm _ hiH).symm
    _ = P (fun _=>1+c)*(∫z : Space×ℝ,W (fun _=>1+c) z ∂volume.prod (volume.restrict S))+
        P (fun _=>1-c)*(∫z : Space×ℝ,W (fun _=>1-c) z ∂volume.prod (volume.restrict S)) := by
      simp_rw [he]
      rw [integral_add (hip.const_mul _) (him.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ P (fun _=>1+c)*(Cp*D)+P (fun _=>1-c)*(Cm*D) :=
      add_le_add (mul_le_mul_of_nonneg_left hbp' (hP _)) (mul_le_mul_of_nonneg_left hbm' (hP _))
    _ ≤ CompactMellinScaleEnvelope.scale L (1-c) (1+c)*(Cp*D)+CompactMellinScaleEnvelope.scale L (1-c) (1+c)*(Cm*D) :=
      add_le_add (mul_le_mul_of_nonneg_right hpp (mul_nonneg hCp.le hD)) (mul_le_mul_of_nonneg_right hpm (mul_nonneg hCm.le hD))
    _ = _ := by dsimp [D];ring

end DirichletWeylBound.SinhShellPrincipalSmallMass
