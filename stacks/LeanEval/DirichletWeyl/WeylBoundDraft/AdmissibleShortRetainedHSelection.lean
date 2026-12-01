module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHSelection
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized StationaryCompactFrequency AdmissibleShortRetainedHCompact

/-- Select the genuine compact-v stationary base box before projecting the original H series. -/
def selected (q : ℕ)(T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(σ : ℝ) : Finset (Index 4) := by
  classical
  exact (AdmissibleShortHeightProfile.large q T K v).filter
    (fun k=>stationary σ v.2 e (PhysicalProfileDyadic.scales k)∈baseBox 2 (1/4))

lemma mem_selected {q K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4} :
    k∈selected q T K v e σ ↔ k∈AdmissibleShortHeightProfile.large q T K v ∧
      stationary σ v.2 e (PhysicalProfileDyadic.scales k)∈baseBox 2 (1/4) := by
  classical
  simp only [selected,Finset.mem_filter]

lemma sum_selected {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈selected q T K v e σ,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ cutoff)=
      ∑k∈AdmissibleShortHeightProfile.large q T K v,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ cutoff := by
  classical
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have ha : stationary σ v.2 e (PhysicalProfileDyadic.scales k)∉baseBox 2 (1/4) := by
    simpa only [Finset.mem_filter,hk,true_and] using hn
  exact series_zero χ hΔ hDT hσ M v e k ha

/-- The actual selected H sum, retaining its original arithmetic coefficients and spatial sign. -/
def signed {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)(σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈selected q T K v e σ,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ cutoff

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ) : ℂ :=
  signed χ T Δ M K 1+signed χ T Δ M K (-1)

lemma compact_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    AdmissibleShortBroadVTailBound.compact χ T Δ M K=value χ T Δ M K := by
  unfold value signed AdmissibleShortBroadVTailBound.compact
  simp_rw [sum_selected χ hΔ hDT (by norm_num : (1:ℝ)^2=1),
    sum_selected χ hΔ hDT (by norm_num : (-1:ℝ)^2=1)]
  rw [AdmissibleShortBroadVTail.series_eq χ hχ]
  simp only [Finset.sum_add_distrib,cutoff]

/-- The original full retained expression equals the selected compact stationary H family
plus the separately bounded genuine physical v-exterior. -/
lemma retained_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    AdmissibleShortBroadSpatialComplement.retained χ T Δ M K=
      value χ T Δ M K+AdmissibleShortBroadVTailBound.exterior χ T Δ M K := by
  rw [AdmissibleShortBroadVTailBound.original_split χ hΔ hDT,compact_eq χ hχ hΔ hDT]

/-- Exact original finiteNEW reduction to the genuine compact-v stationary H family.
All original cutoff, spatial-complement and physical-exterior errors are controlled before projection. -/
theorem exists_error (δ γ : ℝ)(hδ : 0<δ)(hγ : 0<γ)(M : ℕ)(hM : 182≤M) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+value χ T Δ M K)‖≤
        C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  have hA : 0≤(M:ℝ)-182 := by
    have h : (182:ℝ)≤M := by exact_mod_cast hM
    linarith
  obtain ⟨C,hC,hc⟩ := AdmissibleShortBroadPlusReduction.exists_error δ γ hδ hγ M hM
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadVTailBound.exists_bound δ γ ((M:ℝ)-182) hδ hγ hA M
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT64 := (SmallXPowerAbsorption.threshold hq hγ.le
    (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT).1
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hD1 : 1≤Δ := (Real.one_le_rpow hT1 hδ.le).trans hΔ
  have hDT' : Δ≤T := by nlinarith
  have hT2 : 2*(q:ℝ)^γ≤T := (mul_le_mul_of_nonneg_right
    (by nlinarith [Real.pi_gt_three] : (2:ℝ)≤64*Real.pi) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hT
  have he := retained_eq χ hχ hD1 hDT' M K
  have hidentity : AdmissibleShortFiniteRestriction.finite χ false T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+value χ T Δ M K)=
      (AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+AdmissibleShortBroadSpatialComplement.retained χ T Δ M K))+
      AdmissibleShortBroadVTailBound.exterior χ T Δ M K := by rw [he];ring
  rw [hidentity]
  apply (norm_add_le _ _).trans
  have hd' := hd q χ T Δ K hT2 hΔ hDT hK
  simp only [neg_sub] at hd'
  exact (add_le_add (hc q χ hχ T Δ K hT hΔ hDT hK) hd').trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortRetainedHSelection
