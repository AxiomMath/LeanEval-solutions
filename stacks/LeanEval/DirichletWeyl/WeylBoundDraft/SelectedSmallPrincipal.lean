module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallRightLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicTransition
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortActualBranchDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallPrincipal
open Complex Real PhysicalProfileDyadic ProductMellin HOctantPoisson

/-- The literal right-principal contribution of the unchanged full original compact H packet. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) (σ c : ℝ) : ℂ :=
  AnisotropicPrincipalProfile.error χ
    (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      AdmissibleShortRetainedHCompact.cutoff) (fun _=>1+c)) (fun _=>1+c)

/-- An actual complementary small-U packet on the true narrow AFE range has a conductor-uniform
right-principal bound with every fixed derivative, width and transition loss explicit. -/
theorem exists_bound {c ε : ℝ} (hc : 0<c) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ σ ρ θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → 0≤θ →
      v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ →
      k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ →
      ‖term χ T Δ M v e k σ c‖≤
        C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21*T*((q:ℝ)*T)^(20*c+ε+ρ+21*θ/2) := by
  classical
  obtain ⟨C,hC,hb⟩ := AdmissibleShortParabolicTransition.exists_bound hc hε
  obtain ⟨D,hD,hd⟩ := SelectedSmallRightLoss.exists_bound c hc.le
  refine ⟨C*D,by positivity,?_⟩
  intro q _ hcube χ hχ T Δ σ ρ θ M K v e k hT hΔ hDT hσ hθ hv hk
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq hT1
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hk' := (Finset.mem_filter.mp hk).1
  have hU : T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k)≤((q:ℝ)*T)^θ :=
    (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
  have hP : 0≤∏i,scales k i^(1+c) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
  have hT0 : 0<T := by nlinarith [Real.pi_gt_three]
  have hX := AdmissibleShortHGaussianNormalized.center_pos q v.2 (scales k) (scales_pos k)
  have hh := hb hcube χ hχ T Δ σ ((q:ℝ)*T) θ M K v e k hT hΔ hDT hσ hQ hθ hk' hU
  have hs := hd q χ T Δ σ ρ θ K v e k hT (by linarith) hσ hv hk' hU
  have hqe : (q:ℝ)^ε≤((q:ℝ)*T)^ε :=
    Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hT1) hε.le
  change ‖term χ T Δ M v e k σ c‖≤_ at hh
  apply hh.trans
  calc
    _ = (C*(q:ℝ)^ε*((q:ℝ)*T)^(10*θ))*(Δ^20*(∏i,scales k i^(1+c))*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
      (AdmissibleShortHGaussianNormalized.center q v.2 (scales k))^(-3/2:ℝ)/T) := by ring
    _ ≤ (C*((q:ℝ)*T)^ε*((q:ℝ)*T)^(10*θ))*(D*‖AdmissibleShortHFullFamily.coefficient q v‖*
      Δ^21*T*((q:ℝ)*T)^(20*c+ρ+θ/2)) := by
      apply mul_le_mul
      · gcongr
      · exact hs
      · positivity
      · positivity
    _ = _ := by
      have he : ((q:ℝ)*T)^ε*((q:ℝ)*T)^(10*θ)*((q:ℝ)*T)^(20*c+ρ+θ/2)=
          ((q:ℝ)*T)^(20*c+ε+ρ+21*θ/2) := by
        rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
        congr 1
        ring
      calc
        _ = (C*D)*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21*T*
          (((q:ℝ)*T)^ε*((q:ℝ)*T)^(10*θ)*((q:ℝ)*T)^(20*c+ρ+θ/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.SelectedSmallPrincipal
