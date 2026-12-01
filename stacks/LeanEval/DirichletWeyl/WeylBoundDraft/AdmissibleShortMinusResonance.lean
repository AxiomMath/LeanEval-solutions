module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusLargeXBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHeightSmall

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusResonance
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

def middle (q : ℕ) (T : ℝ) (K : ℕ) (v : DyadicTailSummation.Index) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>¬8*T<physicalX q v k ∧ ¬physicalX q v k<T/(32*Real.pi))

lemma thresholds {T : ℝ} (hT : 0≤T) : T/(32*Real.pi)≤8*T := by
  exact (div_le_self hT (by nlinarith [Real.pi_gt_three])).trans (by linarith)

/-- Both original transition endpoints are retained; actual spatial X is genuinely comparable to T. -/
lemma support {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M K : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs){x : Space 4}
    (hx : x∈Function.support (AdmissibleShortSmallXProfile.profile χ true T Δ M v e (middle q T K v))) :
    T/(64*Real.pi)≤numerator v/((q:ℝ)*x 3) ∧ numerator v/((q:ℝ)*x 3)≤16*T := by
  obtain ⟨k,hk,hxk⟩ := AdmissibleShortSmallXProfile.exists_packet χ true T Δ M v e _ hx
  have hcenter := (Finset.mem_filter.mp hk).2
  have hu : physicalX q v k≤8*T := le_of_not_gt hcenter.1
  have hl : T/(32*Real.pi)≤physicalX q v k := le_of_not_gt hcenter.2
  have hb := support_physicalX (q:=q) v hxk
  have he : T/(32*Real.pi)/2=T/(64*Real.pi) := by ring
  constructor <;> linarith [hb.1,hb.2]

lemma sum_partition (q : ℕ) {T : ℝ} (hT : 0≤T) (K : ℕ) (v : DyadicTailSummation.Index)
    (f : Index 4→ℂ) :
    (∑k∈packets 4 K,f k)=(∑k∈AdmissibleShortMinusLargeXProfile.outer q T K v,f k)+
      (∑k∈AdmissibleShortHeightProfile.small q T K v,f k)+∑k∈middle q T K v,f k := by
  simp only [AdmissibleShortMinusLargeXProfile.outer,AdmissibleShortHeightProfile.small,middle,Finset.sum_filter]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hu : 8*T<physicalX q v k
  · have hl : ¬physicalX q v k<T/(32*Real.pi) := not_lt.mpr ((thresholds hT).trans hu.le)
    simp [hu,hl]
  · by_cases hl : physicalX q v k<T/(32*Real.pi) <;> simp [hu,hl]

/-- Exact original finiteNEW identity, before any principal/nonprincipal projection. -/
lemma finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T : ℝ}(hT : 0≤T){Δ : ℝ}(hΔ : 0<Δ)(M K : ℕ)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ true T Δ M=AdmissibleShortHFullFamily.zeroResidual χ true T Δ M+
      AdmissibleShortMinusLargeXBound.value χ T Δ M K+AdmissibleShortHeightSmall.value χ true T Δ M K+
        ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
          ∑k∈middle q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k := by
  rw [AdmissibleShortPhysicalSpectrum.finite_eq χ hχ true T hΔ M K (by positivity) hK]
  have hp (v : DyadicTailSummation.Index) (e : Signs) :=
    sum_partition q hT K v (fun k=>AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k)
  simp_rw [hp]
  simp only [Finset.sum_add_distrib,AdmissibleShortMinusLargeXBound.value,AdmissibleShortHeightSmall.value]
  ring

/-- The ORIGINAL MINUS H contribution reduces to a fixed resonance band with arbitrary
conductor saving. All constants precede q,chi,T,Delta and all actual finite cutoffs. -/
theorem exists_reduction_bound (δ γ A : ℝ)(hδ : 0<δ)(hγ : 0<γ)(hA : 0≤A)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖AdmissibleShortFiniteRestriction.finite χ true T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ true T Δ M+
          ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
            ∑k∈middle q T K v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e k)‖≤C*((q:ℝ)*T)^(-A) := by
  let B : ℝ := (AdmissibleShortPhysicalMassBound.loss M+A)*(1+γ⁻¹)
  obtain ⟨C,hC,hc⟩ := AdmissibleShortMinusLargeXBound.exists_polynomial_bound δ B hδ M
  obtain ⟨D,hD,hd⟩ := AdmissibleShortHeightSmall.exists_bound δ B hδ M
  refine ⟨C+D,by positivity,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq0 : (0:ℝ)<q := by linarith
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hD1 : 1≤Δ := (Real.one_le_rpow (by linarith) hδ.le).trans hΔ
  have he := finite_eq χ hχ (by linarith : 0≤T) (by linarith : 0<Δ) M K hK
  have habsorb := SmallXPowerAbsorption.absorb hq0 (by linarith) hγ hqT
    (AdmissibleShortPhysicalMassBound.loss_nonneg M) hA
  rw [he]
  have heq : ∀ a b c d : ℂ,a+b+c+d-(a+d)=b+c := by intros;ring
  rw [heq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hc q χ hχ T Δ K hT2 hΔ hDT hK) (hd q χ hχ true T Δ K hT64 hΔ hDT hK)).trans
  calc
    _ = (C+D)*(((q:ℝ)*T)^AdmissibleShortPhysicalMassBound.loss M*T^(-B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habsorb (by positivity)

end DirichletWeylBound.AdmissibleShortMinusResonance
