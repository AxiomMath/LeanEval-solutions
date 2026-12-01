module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadMinusLargeX
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHeightSmall
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusResonance
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadMinusResonance
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortMinusResonance

/-- Exact partition of the literal original broad MINUS family before any spectral projection. -/
lemma broad_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    {T : ℝ}(hT : 0≤T){Δ : ℝ}(hΔ : 0<Δ)(M K : ℕ)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) :
    AdmissibleShortBroadHReplacement.broad χ true T Δ M=
      AdmissibleShortBroadMinusLargeX.value χ T Δ M K+AdmissibleShortBroadHeightSmall.value χ true T Δ M K+
        ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
          ∑k∈middle q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e k := by
  unfold AdmissibleShortBroadHReplacement.broad
  simp_rw [←AdmissibleShortBroadPhysicalSpectrum.sum_series χ true T hΔ M K hK]
  have hp (v : DyadicTailSummation.Index) (e : Signs) :=
    sum_partition q hT K v (fun k=>AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e k)
  simp_rw [hp]
  simp only [Finset.sum_add_distrib,AdmissibleShortBroadMinusLargeX.value,AdmissibleShortBroadHeightSmall.value]

/-- The ORIGINAL MINUS H contribution reduces to a fixed resonance band with arbitrary
conductor saving. All constants precede q,chi,T,Delta and all actual finite cutoffs. -/
theorem exists_reduction_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortBroadHReplacement.broad χ true T Δ M-
        (
          ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
            ∑k∈middle q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e k)‖≤C*((q:ℝ)*T)^(-A) := by
  let B : ℝ := (AdmissibleShortBroadPhysicalMassBound.loss M+A)*(1+γ⁻¹)
  obtain ⟨C,hC,hc⟩ := AdmissibleShortBroadMinusLargeX.exists_polynomial_bound δ B hδ M
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadHeightSmall.exists_bound δ B hδ M
  refine ⟨C+D,by positivity,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by linarith
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hD1 : 1≤Δ := (Real.one_le_rpow (by linarith) hδ.le).trans hΔ
  have he := broad_eq χ (by linarith : 0≤T) (by linarith : 0<Δ) M K hK
  have habsorb := SmallXPowerAbsorption.absorb hq0 (by linarith) hγ hqT
    (AdmissibleShortBroadPhysicalMassBound.loss_nonneg M) hA
  rw [he]
  have heq : ∀ a b c : ℂ,a+b+c-c=a+b := by intros;ring
  rw [heq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hc q χ hχ T Δ K hT2 hΔ hDT hK) (hd q χ hχ true T Δ K hT64 hΔ hDT hK)).trans
  calc
    _ = (C+D)*(((q:ℝ)*T)^AdmissibleShortBroadPhysicalMassBound.loss M*T^(-B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habsorb (by positivity)

end DirichletWeylBound.AdmissibleShortBroadMinusResonance
