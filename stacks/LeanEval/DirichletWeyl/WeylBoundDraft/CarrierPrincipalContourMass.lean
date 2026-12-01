module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalSmallMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalContourMass
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Actual finite-contour Data and its explicit mass: horizontal and transverse exterior
savings R^-N plus genuine lower-y saving U^-A, with all width and mixed Mellin scales. -/
theorem exists_bound (c : ℝ) (hc : 0<c) (hc2 : c<1/2) {d D : ℝ} (hd : 0<d) (hdD : d≤D)
    (N A : ℕ) : ∃τ : ℝ,0<τ ∧ ∃Ce : ℝ,0<Ce ∧ ∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀R B : ℝ,1≤R → 0≤B → 2*R≤τ*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) →
    let L := PhysicalProfileDyadic.scales k
    let X := center q v.2 L
    let U := T^2/X
    let F := CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D
    let E := Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^(14+N)*X^(-3/2:ℝ)/T
    let H := PrincipalContourRadial.horizontal L c R E N
    AnisotropicPrincipalErrorData.Data χ L F c R 1 (B*U) H H ∧
    (∫y in Icc (-(B*U)) (B*U),AnisotropicPrincipalErrorIntegral.mass L F c R H H y)≤
      C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*X^(-3/2:ℝ)/T*
        (Δ^(14+N)*(B*U)*(1+B*U)^8/R^N+Δ^13*U^(-(A:ℝ))) := by
  obtain ⟨Ce,hCe,hdta⟩ := CarrierPrincipalContourData.exists_data c hc hc2 hd hdD N
  obtain ⟨τ,hτ,hs⟩ := CarrierPrincipalSmallMass.exists_bound hd hdD
  obtain ⟨Cs,hCs,hs⟩ := hs c hc.le A
  let K := 8*(2+(|1-c|+|1+c|))^8*Ce*
    (4*c+2*PrincipalContourRadial.oneMass/c^4)*PrincipalContourRadial.threeMass
  have hK : 0≤K := by
    have h1 := PrincipalContourRadial.oneMass_nonneg
    have h3 := PrincipalContourRadial.threeMass_nonneg
    dsimp [K]
    positivity
  let C := 1+K+Cs/c^4
  have hC : 0<C := by dsimp [C];positivity
  have hKC : K≤C := by
    dsimp [C]
    have h : 0≤Cs/c^4 := by positivity
    linarith
  have hsC : Cs/c^4≤C := by dsimp [C];linarith
  refine ⟨τ,hτ,Ce,hCe,C,hC,?_⟩
  intro q iq hq χ hχ T Δ σ b θ M Kcut v e k hT hΔ hDT hσ hbt hk hθ hU R B hR hB hsmall
  dsimp only
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let U := T^2/X
  let F := CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D
  let E := Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^(14+N)*X^(-3/2:ℝ)/T
  have hXp : 0<X := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hUp : 0<U := by dsimp [U];positivity
  have hY : 0≤B*U := by positivity
  obtain ⟨hdata,hmass⟩ := hdta hq χ hχ T Δ σ b θ M Kcut v e k hT hΔ hDT hσ hbt hk hθ hU R (B*U) hR hY
  have hlow := hs χ T Δ σ b θ M Kcut v e k hT hΔ hDT hσ hbt hk hθ hU R hsmall
  let P := CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
    ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*X^(-3/2:ℝ)/T
  let big := Δ^(14+N)*(B*U)*(1+B*U)^8/R^N
  let low := Δ^13*U^(-(A:ℝ))
  have hP : 0≤P := by
    have h := (CompactMellinScaleEnvelope.scale_pos L (PhysicalProfileDyadic.scales_pos k) (1-c) (1+c)).le
    dsimp [P];positivity
  have hbig : 0≤big := by dsimp [big];positivity
  have hlow0 : 0≤low := by dsimp [low];positivity
  have hlarge : 8*(B*U)*PrincipalContourEdges.coefficient L c R E N (B*U)*PrincipalContourRadial.threeMass=K*(P*big) := by
    unfold PrincipalContourEdges.coefficient CoordinatePrincipalRadial.coefficient
    rw [abs_of_nonneg hY]
    dsimp [E,K,P,big]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hsmall' : (∫y in Icc (-(2*R)) (2*R),PrincipalContourMass.smallSlice L F c y)/c^4≤(Cs/c^4)*(P*low) := by
    exact (div_le_div_of_nonneg_right hlow (by positivity : 0≤c^4)).trans_eq (by dsimp [P,low,U,X,L];simp only [div_eq_mul_inv];ac_rfl)
  refine ⟨hdata,?_⟩
  calc
    _ ≤ 8*(B*U)*PrincipalContourEdges.coefficient L c R E N (B*U)*PrincipalContourRadial.threeMass+
        (∫y in Icc (-(2*R)) (2*R),PrincipalContourMass.smallSlice L F c y)/c^4 := hmass
    _ ≤ K*(P*big)+(Cs/c^4)*(P*low) := by rw [hlarge];exact add_le_add le_rfl hsmall'
    _ ≤ C*(P*big)+C*(P*low) := add_le_add (mul_le_mul_of_nonneg_right hKC (mul_nonneg hP hbig))
      (mul_le_mul_of_nonneg_right hsC (mul_nonneg hP hlow0))
    _ = _ := by dsimp [P,big,low,U,X,L];simp only [mul_add,div_eq_mul_inv];ac_rfl

end DirichletWeylBound.CarrierPrincipalContourMass
