module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHPrincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedFamilyDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhOriginalPrincipalFamily
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized

/-- Irrelevant broad packets have zero actual principal profile before projection. -/
lemma principal_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r σ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){k : Index 4}(hk : k∈packets 4 K)
    (hn : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K)(ρ : Fin 4→ℝ) :
    AnisotropicPrincipalProfile.error χ
      (verticalSpectrum (AdmissibleShortSinhHProfile.profile χ T Δ R r M v e k σ) ρ) ρ=0 := by
  simp only [SinhBroadShellSelection.profile_zero χ T Δ R r σ M K v e hk hn,
    AnisotropicPrincipalProfile.error,verticalSpectrum,ProductMellin.mellin,Pi.zero_apply,mul_zero,integral_zero,zero_mul]

/-- Exact projection of the original middle family uses the actual zero profile,
so no discarded principal mass or residue stratum is hidden. -/
lemma principal_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R ε : ℝ)(M K N : ℕ) :
    SinhRetainedFamilyDecomposition.principal χ T Δ R M K N (fun _=>1+(1/2-ε))=
      SinhHPrincipalFamily.family χ T Δ R ε M N (SinhBroadShellSelection.selected q T M K) := by
  unfold SinhRetainedFamilyDecomposition.principal SinhHPrincipalFamily.family SinhHPrincipalFamily.signed
  simp only [←Finset.sum_add_distrib,AdmissibleShortSinhPrincipalResidue.principal]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro k hk hn
  have hnot : k∉BroadPhysicalPacketCount.relevant (AdmissibleShortHFullFamily.cutoffs q T M) K := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨hk,h⟩)
  apply Finset.sum_eq_zero
  intro n _
  rw [principal_zero χ T Δ R (SinhDyadicMass.radius n) 1 M K v e (Finset.mem_filter.mp hk).1 hnot,
    principal_zero χ T Δ R (SinhDyadicMass.radius n) (-1) M K v e (Finset.mem_filter.mp hk).1 hnot,add_zero]

/-- Complete literal original middle principal family has the sharp T*Q^epsilon
bound on a genuine right contour, with both signs and arbitrary inward depth. -/
theorem exists_bound (η E : ℝ)(hη : 0<η)(hE : 0<E)(M : ℕ) :
    ∃ε C R₀ : ℝ,0<ε ∧ ε<1/2 ∧ 0<C ∧ 4≤R₀ ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ : ℝ,∀K N : ℕ,
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    ‖SinhRetainedFamilyDecomposition.principal χ T Δ (((q:ℝ)*T)^η) M K N (fun _=>1+(1/2-ε))‖≤
      C*T*((q:ℝ)*T)^E := by
  let ε := min (1/4:ℝ) (E/23)
  have hε : 0<ε := lt_min (by norm_num) (div_pos hE (by norm_num))
  have hε2 : ε<1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεE : 23*ε≤E := by have h := min_le_right (1/4:ℝ) (E/23);dsimp only [ε];linarith only [h]
  obtain ⟨C,R₀,hC,hR₀,hb⟩ := SinhHPrincipalFamily.exists_bound η ε hη hε hε2 M
  refine ⟨ε,C,R₀,hε,hε2,hC,hR₀,?_⟩
  intro q _ hq χ hχ T Δ K N hT hΔ hDT hR
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  rw [principal_eq]
  apply (hb q hq χ hχ T Δ N K (SinhBroadShellSelection.selected q T M K) hT hΔ hDT hR
    (fun v _ k hk=>(Finset.mem_filter.mp hk).2) ?_).trans
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hεE) (by positivity)
  · intro v _ k hk
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    rw [SinhBroadShellSelection.center_eq]
    constructor
    · have hl := le_of_not_gt hm.2
      exact (div_le_div_of_nonneg_left hT0.le (by positivity : 0<32*Real.pi)
        (by nlinarith [Real.pi_pos] : 32*Real.pi≤64*Real.pi)).trans hl
    · have hh := le_of_not_gt hm.1
      linarith only [hh,hT0]

end DirichletWeylBound.SinhOriginalPrincipalFamily
