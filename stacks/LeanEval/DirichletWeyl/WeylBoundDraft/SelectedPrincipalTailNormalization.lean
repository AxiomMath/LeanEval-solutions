module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreScaleBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedAmplitudeBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalTailNormalization
open Complex Real Set MeasureTheory PhysicalProfileDyadic

/-- A coarse but uniform polynomial bounds every original right-contour scale. -/
lemma product_le {q : ℕ} [NeZero q] {T σ c : ℝ} {K : ℕ}
    {v : DyadicTailSummation.Index} {e : HOctantPoisson.Signs} {k : Index 4}
    (hT : 64*Real.pi≤T) (hσ : σ^2=1) (hc : 0<c) (hc1 : c≤1)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    (∏i,scales k i^(1+c))≤SelectedCoreScaleBounds.constant^8*((q:ℝ)*T)^40 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ1 : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hbase : 1≤SelectedCoreScaleBounds.constant*((q:ℝ)*T)^5 :=
    one_le_mul_of_one_le_of_one_le SelectedCoreScaleBounds.constant_one (one_le_pow₀ hQ1)
  calc
    _ ≤ ∏_i : Fin 4,(SelectedCoreScaleBounds.constant*((q:ℝ)*T)^5)^2 := by
      apply Finset.prod_le_prod₀ (fun i _=>Real.rpow_nonneg (scales_pos k i).le _)
      intro i _
      exact (Real.rpow_le_rpow (scales_pos k i).le (SelectedCoreScaleBounds.scales_le hT hσ hv hk i) (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le hbase (show 1+c≤(2:ℝ) by linarith)).trans_eq (by rw [Real.rpow_two]))
    _ = _ := by simp;ring

/-- Original amplitudes and every Mellin dilation factor are absorbed while retaining
exactly the original harmonic coefficient for the outer sum. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    ∃B : ℝ,1≤B ∧ ∀θ E : ℝ,0<θ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : HOctantPoisson.Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ((q:ℝ)*T)^θ≤T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k) →
    ‖SelectedPrincipalTail.term χ T Δ M v e k σ b d D c B‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(-E) := by
  obtain ⟨B,hB,hb⟩ := SelectedPrincipalTail.exists_bound hd hdD c hc
  refine ⟨B,hB,?_⟩
  intro θ E hθ
  obtain ⟨C,hC,ht⟩ := hb θ (E+47) hθ
  refine ⟨C*SelectedCoreScaleBounds.constant^8*(4/Real.pi),by positivity [SelectedCoreScaleBounds.constant_pos],?_⟩
  intro q iq hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hv hk hU
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ2 : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hprod := product_le hT hσ hc hc1 hv hk
  have hamp := AdmissibleShortRetainedAmplitudeBound.amplitude_le χ hT1 hΔ hDT hQ2 hv k
  have hp : ((q:ℝ)*T)^40*((q:ℝ)*T)^7*((q:ℝ)*T)^(-(E+47))=((q:ℝ)*T)^(-E) := by
    rw [←Real.rpow_natCast _ 40,←Real.rpow_natCast _ 7,←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    norm_num
  calc
    _ ≤ C*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-(E+47)) :=
      ht q hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hk hU
    _ ≤ C*(SelectedCoreScaleBounds.constant^8*((q:ℝ)*T)^40)*
        ((4/Real.pi)*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^7)*((q:ℝ)*T)^(-(E+47)) := by
      gcongr
    _ = (C*SelectedCoreScaleBounds.constant^8*(4/Real.pi))*‖AdmissibleShortHFullFamily.coefficient q v‖*
        (((q:ℝ)*T)^40*((q:ℝ)*T)^7*((q:ℝ)*T)^(-(E+47))) := by ring
    _ = _ := by rw [hp]

end DirichletWeylBound.SelectedPrincipalTailNormalization
