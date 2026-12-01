module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicExteriorJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierExteriorRawJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileOperations
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRawJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierParabolicExteriorRawJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortTransverseDensityJets CarrierTransverseRemainder CarrierTransverseRawJets

/-- Genuine weighted original Mellin logjet mass of the full parabolic exterior. -/
theorem exists_mass_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A){ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)
    {δ : ℝ}(hδ : δ≤1/4)(hψs : Function.support ψ⊆Icc (-δ) δ)
    {α β γ D : ℝ}(hα : 0<α)(hβ : 0<β)(hγ : 0≤γ)(hD : 1≤D)(hDhigh : 4≤CarrierSlopeBounds.lower α*D)
    (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀σ T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3∧scaled a z∈A) →
    (∀z∈F.supportSet,α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u) →
    let κ := fun v=>ψ v*(1-CarrierDyadicPartition.cutoff (v/(D*CarrierParabolicScale.radius T (Real.exp u))))
    (∫z : Space,‖iteratedFDeriv ℝ N (CompactLogMellin.weighted
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) ρ) z‖)≤
      C*Δ^(2*N+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u) := by
  obtain ⟨C,hC,hb⟩ := CarrierParabolicExteriorJets.exists_bound (UniformLogProfileOperations.mellinWeight F ρ) hA hψ hδ hψs hα hβ hγ hD hDhigh N j l m
  let V : ℝ := (volume F.supportSet).toReal
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
  let κ := fun v=>ψ v*(1-CarrierDyadicPartition.cutoff (v/(D*CarrierParabolicScale.radius T (Real.exp u))))
  have hκ : ContDiff ℝ ∞ κ := hψ.mul (contDiff_const.sub (CarrierDyadicPartition.smooth_cutoff.comp (by fun_prop)))
  have hκc : HasCompactSupport κ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs).mul_right
  have hΨ := F.smooth p
  have hΨc := F.compact_value p
  let f := CompactLogMellin.weighted (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted
    (CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκ hκc hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a) ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted
    (compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a) ρ
  have hi : Integrable (fun z => ‖iteratedFDeriv ℝ N f z‖) :=
    ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv N)).norm
  let B : ℝ := C*Δ^(2*N+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u)
  have hR := CarrierParabolicScale.positive hT (Real.exp_pos u)
  have hB : 0≤B := by dsimp [B];positivity
  have hp (z : Space) : ‖iteratedFDeriv ℝ N f z‖≤B := by
    dsimp only [f]
    rw [weighted_original_eq]
    have hh := hb p χ (Real.exp u) σ (-1) T Δ b u r₁ r₂ x a (Real.exp_pos u) hT hσ (by norm_num) hΔ hDT hbt hx
    simp only [UniformLogProfileOperations.mellinWeight_value] at hh
    exact hh (fun z hz => hpar z (support_weight (F.value p) ρ hz)) hξ z
  have hsupp : tsupport f⊆tsupport (F.value p) := by
    apply closure_mono
    intro z hz h0
    exact hz (by simp [f,CompactLogMellin.weighted,original_eq,h0])
  have hz (z : Space) (hz : z∉F.supportSet) : ‖iteratedFDeriv ℝ N f z‖=0 := by
    have he : iteratedFDeriv ℝ N f z=0 := by
      by_contra hn
      exact hz (F.support p (hsupp (support_iteratedFDeriv_subset N hn)))
    simp [he]
  change (∫z : Space,‖iteratedFDeriv ℝ N f z‖)≤_
  calc
    _ = ∫z in F.supportSet,‖iteratedFDeriv ℝ N f z‖ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫_z : Space in F.supportSet,B := setIntegral_mono_on hi.integrableOn
      (integrableOn_const F.compact.measure_lt_top.ne) F.compact.measurableSet (fun z _ => hp z)
    _ = V*B := by rw [setIntegral_const,smul_eq_mul];rfl
    _ ≤ (V+1)*B := by gcongr;linarith
    _ = _ := by dsimp [B];ring

end DirichletWeylBound.CarrierParabolicExteriorRawJets
