module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFTailSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRemainderBudget
public import LeanEval.DirichletWeyl.WeylBoundDraft.InverseScaleSaving

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalTail
open Complex Real Set MeasureTheory PhysicalProfileDyadic
open AdmissibleShortHGaussianNormalized

/-- The actual omitted principal spectrum beyond the fixed multiple B of U. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : Index 4)
    (σ b d D c B : ℝ) : ℂ :=
  AnisotropicPrincipalProfile.error χ
    (CarrierRetainedCoreFTailSpectrum.spectrum χ T Δ M v e k σ b d D (fun _=>1+c)
      (Icc (-(B*(T^2/center q v.2 (scales k)))) (B*(T^2/center q v.2 (scales k)) ))ᶜ) (fun _=>1+c)

/-- A single fixed scalar truncation retains arbitrary saving on every true large-U
packet. The original amplitude and physical Mellin scales are explicit. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (c : ℝ) (hc : 0<c) :
    ∃B : ℝ,1≤B ∧ ∀θ E : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : HOctantPoisson.Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k) →
    ‖term χ T Δ M v e k σ b d D c B‖≤
      C*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-E) := by
  obtain ⟨τ,hτ,ht⟩ := CarrierRetainedCoreFTailSpectrum.exists_principal_bound hd hdD c 1 hc (by norm_num)
  refine ⟨max 1 τ,le_max_left _ _,?_⟩
  intro θ E hθ
  obtain ⟨N,hN⟩ := InverseScaleSaving.exists_order θ E hθ
  obtain ⟨C,hC,hb⟩ := ht N
  refine ⟨C*CarrierSelectedRemainderBudget.constant,mul_pos hC CarrierSelectedRemainderBudget.constant_pos,?_⟩
  intro q iq hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hk hU
  let Q : ℝ := (q:ℝ)*T
  let X := center q v.2 (scales k)
  let U := T^2/X
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ1 : 1≤Q := by dsimp [Q];nlinarith
  have hX : 0<X := center_pos q v.2 _ (scales_pos k)
  have hU0 : 0<U := by dsimp [U];positivity
  have hout (y : ℝ) (hy : y∈(Icc (-(max 1 τ*U)) (max 1 τ*U))ᶜ) : τ*U≤|y| := by
    have hy' : max 1 τ*U < |y| := by
      by_contra hh
      exact hy (abs_le.mp (le_of_not_gt hh))
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 τ) hU0.le).trans hy'.le
  have hh := hb hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ.le hU
    (Icc (-(max 1 τ*U)) (max 1 τ*U))ᶜ measurableSet_Icc.compl hout
  rw [Real.rpow_one] at hh
  have hgeom := CarrierSelectedRemainderBudget.geometric_le hT1 hX
    (AdmissibleShortRetainedHGeometry.center_lower hk)
  have hsave := hN Q U (q:ℝ) Δ hQ1 (Nat.cast_nonneg q)
    (le_mul_of_one_le_right (Nat.cast_nonneg q) hT1) (by linarith) (by dsimp [Q];nlinarith) hU
  have hG : 0≤CarrierSelectedRemainderBudget.constant := CarrierSelectedRemainderBudget.constant_pos.le
  have hprod : 0≤∏i,scales k i^(1+c) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
  calc
    _ ≤ (C*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖)*
        (X^(-3/2:ℝ)*(T/X))*((q:ℝ)*Δ^5/U^N) := hh.trans_eq (by dsimp [X,U];ring)
    _ ≤ (C*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖)*
        CarrierSelectedRemainderBudget.constant*Q^(-E) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgeom (by positivity)) hsave (by positivity) (by positivity)
    _ = _ := by dsimp [Q];ring

end DirichletWeylBound.SelectedPrincipalTail
