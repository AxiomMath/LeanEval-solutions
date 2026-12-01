module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHeightSmall
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadSpatialComplement
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallXPowerAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadPlusReduction
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortBroadPhysicalMassBound

lemma broad_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ)
    (hK : ∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) :
    AdmissibleShortBroadHReplacement.broad χ false T Δ M=
      AdmissibleShortBroadHeightSmall.value χ false T Δ M K+
      AdmissibleShortBroadSpatialComplement.retained χ T Δ M K+
      AdmissibleShortBroadSpatialComplement.remainder χ T Δ M K := by
  unfold AdmissibleShortBroadHReplacement.broad
  simp_rw [←AdmissibleShortBroadPhysicalSpectrum.sum_series χ false T (by linarith : 0<Δ) M K hK]
  have he (v : DyadicTailSummation.Index)(e : Signs) :
      (∑k∈packets 4 K,AdmissibleShortBroadPhysicalSpectrum.series χ false T Δ M v e k)=
      (∑k∈AdmissibleShortHeightProfile.small q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ false T Δ M v e k)+
      ∑k∈AdmissibleShortHeightProfile.large q T K v,AdmissibleShortBroadPhysicalSpectrum.series χ false T Δ M v e k :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [he,Finset.sum_add_distrib]
  rw [AdmissibleShortBroadSpatialComplement.decomposition χ hχ hΔ hDT]
  unfold AdmissibleShortBroadHeightSmall.value
  ring

/-- The actual broad PLUS H family reduces to its retained stationary spatial part. -/
theorem exists_polynomial_bound (δ B : ℝ)(hδ : 0<δ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortBroadHReplacement.broad χ false T Δ M-
        AdmissibleShortBroadSpatialComplement.retained χ T Δ M K‖≤
        C*((q:ℝ)*T)^loss M*T^(-B) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortBroadHeightSmall.exists_bound δ B hδ M
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadSpatialComplement.exists_bound B M
  refine ⟨C+D,by positivity,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hD1 : 1≤Δ := (Real.one_le_rpow hT1 hδ.le).trans hΔ
  have hDT' : Δ≤T := by nlinarith
  rw [broad_eq χ hχ hD1 hDT' M K hK]
  have he : AdmissibleShortBroadHeightSmall.value χ false T Δ M K+
      AdmissibleShortBroadSpatialComplement.retained χ T Δ M K+
      AdmissibleShortBroadSpatialComplement.remainder χ T Δ M K-
      AdmissibleShortBroadSpatialComplement.retained χ T Δ M K=
      AdmissibleShortBroadHeightSmall.value χ false T Δ M K+
      AdmissibleShortBroadSpatialComplement.remainder χ T Δ M K := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (hc q χ hχ false T Δ K hT hΔ hDT hK)
    (hd q χ T Δ K hT hD1 hDT' hK)).trans_eq (by ring))

/-- Literal original finiteNEW reduces to the genuine broad retained PLUS H family,
with both original cutoff boundary corrections already estimated before projection. -/
theorem exists_error (δ γ : ℝ)(hδ : 0<δ)(hγ : 0<γ)(M : ℕ)(hM : 182≤M) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(T Δ : ℝ)(K : ℕ),64*Real.pi*(q:ℝ)^γ≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      ‖AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+
          AdmissibleShortBroadSpatialComplement.retained χ T Δ M K)‖≤C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  have hA : 0≤(M:ℝ)-182 := by
    have h : (182:ℝ)≤M := by exact_mod_cast hM
    linarith
  obtain ⟨C,hC,hc⟩ := AdmissibleShortBroadHReplacement.exists_error δ γ hδ hγ M hM
  obtain ⟨D,hD,hd⟩ := exists_polynomial_bound δ ((loss M+((M:ℝ)-182))*(1+γ⁻¹)) hδ M
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro q iq χ hχ T Δ K hT hΔ hDT hK
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  obtain ⟨hT64,hqT⟩ := SmallXPowerAbsorption.threshold hq hγ.le
    (by nlinarith [Real.pi_gt_three] : 1≤64*Real.pi) hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hr : ‖AdmissibleShortBroadHReplacement.broad χ false T Δ M-
      AdmissibleShortBroadSpatialComplement.retained χ T Δ M K‖≤D*((q:ℝ)*T)^(182-(M:ℝ)) := by
    apply (hd q χ hχ T Δ K hT64 hΔ hDT hK).trans
    rw [mul_assoc]
    have hp := SmallXPowerAbsorption.absorb (by linarith : (0:ℝ)<q) hT1 hγ hqT (loss_nonneg M) hA
    simpa only [neg_sub] using mul_le_mul_of_nonneg_left hp hD.le
  have he : AdmissibleShortFiniteRestriction.finite χ false T Δ M-
      (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+AdmissibleShortBroadSpatialComplement.retained χ T Δ M K)=
      (AdmissibleShortFiniteRestriction.finite χ false T Δ M-
        (AdmissibleShortHFullFamily.zeroResidual χ false T Δ M+AdmissibleShortBroadHReplacement.broad χ false T Δ M))+
      (AdmissibleShortBroadHReplacement.broad χ false T Δ M-AdmissibleShortBroadSpatialComplement.retained χ T Δ M K) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (hc q χ hχ T Δ hT hΔ hDT false) hr).trans_eq (by ring))

end DirichletWeylBound.AdmissibleShortBroadPlusReduction
