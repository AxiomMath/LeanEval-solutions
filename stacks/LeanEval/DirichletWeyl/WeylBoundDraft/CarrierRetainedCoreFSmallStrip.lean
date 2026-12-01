module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFLowerMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalSmallStripMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFSmallStrip
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- Full small-y mass of the actual selected core, with the principal degree-n weight.
Arbitrary scalar decay compensates the n+1 powers from weight and strip length. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀ (ρ : Fin 4 → ℝ) (n A : ℕ),∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let U := T^2/center q v.2 (PhysicalProfileDyadic.scales k)
    let F : Space×ℝ → ℂ := fun p => CarrierSelectedCoreF.value χ T Δ M v e k σ b
      AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ p.1) p.2
    Integrable (fun p : Space×ℝ => (1+‖ProductMellin.verticalLine ρ p.1‖+|p.2|)^n*‖F p‖)
      (volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U)))) ∧
    (∫p : Space×ℝ,(1+‖ProductMellin.verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
      ∂volume.prod (volume.restrict (Icc (-(τ*U)) (τ*U))))≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^(n+5)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*U^((n:ℝ)+1-(A:ℝ)) := by
  obtain ⟨τ,hτ,hb⟩ := CarrierRetainedCoreFLowerMass.exists_bound hd hdD
  refine ⟨τ,hτ,?_⟩
  intro ρ n A
  obtain ⟨Ce,hCe,he⟩ := hb ρ n A
  refine ⟨Ce*2*τ*(1+τ)^n,by positivity,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  let X := center q v.2 (PhysicalProfileDyadic.scales k)
  let U := T^2/X
  let B := Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
    Δ^(n+5)*X^(-3/2:ℝ)*(T/X)
  have hXp : 0<X := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hUp : 0<U := by dsimp [U];positivity
  have hU1 : 1≤U := (Real.one_le_rpow (CarrierCoreFCapScale.selected_conductor_one q hT) hθ).trans hU
  have hB : 0≤B := by dsimp [B];positivity
  have hc := CarrierRetainedCoreFContinuity.joint hd hdD ρ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  obtain ⟨hi,hm⟩ := VerticalSmallStripMass.bound ρ n _ hc (R:=τ*U) (B:=B*U^(-(A:ℝ)))
    (by positivity) (by positivity) (by
      intro y hy
      obtain ⟨hi,hh⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU y (abs_le.mpr hy)
      refine ⟨hi,hh.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hB
      exact Real.rpow_le_rpow_of_nonpos hUp (by
        change U≤1+2*Real.pi*U+|y|
        nlinarith [Real.pi_gt_three,abs_nonneg y]) (neg_nonpos.mpr (Nat.cast_nonneg A)))
  refine ⟨hi,hm.trans ?_⟩
  have hbase : 1+τ*U≤(1+τ)*U := by nlinarith
  have hpow : U*U^n*U^(-(A:ℝ))=U^((n:ℝ)+1-(A:ℝ)) := by
    calc
      _ = U^(n:ℝ)*U^(1:ℝ)*U^(-(A:ℝ)) := by rw [Real.rpow_natCast,Real.rpow_one];ring
      _ = U^((n:ℝ)+1)*U^(-(A:ℝ)) := by rw [Real.rpow_add hUp]
      _ = _ := by rw [←Real.rpow_add hUp];simp only [sub_eq_add_neg]
  calc
    _ ≤ 2*(τ*U)*((1+τ)*U)^n*(B*U^(-(A:ℝ))) := by gcongr
    _ = (2*τ*(1+τ)^n*B)*(U*U^n*U^(-(A:ℝ))) := by rw [mul_pow];ring
    _ = _ := by rw [hpow];dsimp [B,U,X];ring

end DirichletWeylBound.CarrierRetainedCoreFSmallStrip
