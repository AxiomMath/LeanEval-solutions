module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLargeURemainderFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSelection
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCarrierCoreParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortActualBranchDecomposition
open Complex Real Set MeasureTheory PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized

def small (q : ℕ)(T θ : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(σ : ℝ) : Finset (Index 4) := by
  classical
  exact (AdmissibleShortRetainedHSelection.selected q T K v e σ).filter
    (fun k => ¬((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k))

def coreSeries {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ) : ℂ :=
  AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ
    (AdmissibleShortRetainedHCore.core
      (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
      (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower)
      (AdmissibleShortRetainedHRemainderMatch.radius q T v k))

def signed {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ θ : ℝ)(M K : ℕ)(σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ((∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,coreSeries χ T Δ M v e k σ)+
      ∑k∈small q T θ K v e σ,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ θ : ℝ)(M K : ℕ) : ℂ :=
  signed χ T Δ θ M K 1+signed χ T Δ θ M K (-1)

/-- Exact partition of the original selected H sum: the large-U core and the full
small-U/transition profile are retained; only the proved large-U remainder is separated. -/
lemma packet_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈AdmissibleShortRetainedHSelection.selected q T K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)=
    ((∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,coreSeries χ T Δ M v e k σ)+
      ∑k∈small q T θ K v e σ,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)+
      ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,AdmissibleShortLargeURemainder.series χ T Δ M v e k σ := by
  classical
  have hp := (Finset.sum_filter_add_sum_filter_not
    (AdmissibleShortRetainedHSelection.selected q T K v e σ)
    (fun k => ((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k))
    (fun k => AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)).symm
  change _=(∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)+
    ∑k∈small q T θ K v e σ,AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff at hp
  rw [hp]
  have hs : (∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff)=
      (∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,coreSeries χ T Δ M v e k σ)+
      ∑k∈AdmissibleShortLargeURemainderFamily.selected q T θ K v e σ,AdmissibleShortLargeURemainder.series χ T Δ M v e k σ := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact AdmissibleShortRetainedHCore.series_split χ hΔ hDT hσ M v e k _ _ _
  rw [hs]
  ring

lemma signed_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(θ : ℝ)(M K : ℕ) :
    AdmissibleShortRetainedHSelection.signed χ T Δ M K σ=
      signed χ T Δ θ M K σ+AdmissibleShortLargeURemainderFamily.signed χ T Δ θ M K σ := by
  unfold AdmissibleShortRetainedHSelection.signed
  simp_rw [packet_split χ hΔ hDT hσ θ M K]
  simp only [Finset.sum_add_distrib,signed,AdmissibleShortLargeURemainderFamily.signed]

lemma value_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(θ : ℝ)(M K : ℕ) :
    AdmissibleShortRetainedHSelection.value χ T Δ M K=
      value χ T Δ θ M K+AdmissibleShortLargeURemainderFamily.value χ T Δ θ M K := by
  unfold AdmissibleShortRetainedHSelection.value value AdmissibleShortLargeURemainderFamily.value
  rw [signed_split χ hΔ hDT (by norm_num : (1:ℝ)^2=1),
    signed_split χ hΔ hDT (by norm_num : (-1:ℝ)^2=1)]
  ring

/-- Original PLUS finiteNEW differs from the untouched zero stratum plus the true
large-U core and full complementary selected profile by the original cutoff-saving error. -/
theorem exists_error {Ap : ℝ}(hAp : 2≤Ap)(hprime : PrimeFieldCharacterSumBound Ap)
    (δ γ θ : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hθ : 0<θ)(M : ℕ)(hM : 182≤M) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(T Δ : ℝ)(K : ℕ),
    64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ‖AdmissibleShortFiniteRestriction.finite χ false T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+value χ T Δ θ M K)‖≤
      C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortRetainedHSelection.exists_error δ γ hδ hγ M hM
  obtain ⟨D,hD,hd⟩ := AdmissibleShortLargeURemainderFamily.exists_bound hAp hprime θ ((M:ℝ)-182) hθ M
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro q iq hq χ hχ T Δ K hT hΔ hDT hK
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hΔ1 : 1≤Δ := (Real.one_le_rpow hT1 hδ.le).trans hΔ
  have hΔT : Δ≤T := by nlinarith
  have he := hc q χ hχ T Δ K hT hΔ hDT hK
  have hr := hd q hq χ hχ T Δ K hT64 hΔ1 hDT
  rw [show -((M:ℝ)-182)=182-(M:ℝ) by ring] at hr
  have hsplit := value_split χ hΔ1 hΔT θ M K
  have hidentity : AdmissibleShortFiniteRestriction.finite χ false T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+value χ T Δ θ M K)=
      (AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+AdmissibleShortRetainedHSelection.value χ T Δ M K))+
        AdmissibleShortLargeURemainderFamily.value χ T Δ θ M K := by rw [hsplit];ring
  rw [hidentity]
  exact ((norm_add_le _ _).trans (add_le_add he hr)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortActualBranchDecomposition
