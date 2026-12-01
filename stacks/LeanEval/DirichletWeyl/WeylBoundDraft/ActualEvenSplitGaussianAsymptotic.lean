module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualEvenGaussianRay
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualEvenSplitGaussianAsymptotic
open Complex MeasureTheory Set Filter
open OriginalCubicSpectralBasis TernaryThetaRamifiedSplitGeometry
open TernaryThetaRamifiedSplitPeriod (rayPeriod)
open TernaryThetaRamifiedEvenOrbitPeriods
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (B : Basis χ) (k : B.ι)

lemma origin_zero_iff (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) 0=0 ↔ B.central k=0 := by
  rw [TernaryThetaRamifiedEvenSplitPeriod.actual_ray_zero χ (B.vector k) (B.lam k) (B.he k)]
  have H := OriginalEvenCentralPeriod.period_zero_iff χ (B.vector k) (B.lam k) (B.he k)
    hχ (B.positive k) hρ
  simpa only [Basis.central,hk,Complex.ofReal_one] using H

lemma ray_zero_iff (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))=0 ↔ B.central k=0 := by
  let A := rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
  have hzero : A 0=0 ↔ B.central k=0 := origin_zero_iff B k hk hχ hρ
  constructor
  · intro hA
    exact hzero.mp (congrFun hA 0)
  · intro hL
    have he : (fun s : ℝ=>A (-s))=A :=
      funext (TernaryThetaRamifiedEvenSplitPeriod.basis_ray_even χ B k hk hχ)
    have hd : deriv A 0=0 := by
      have H := deriv_comp_neg A 0
      rw [he,neg_zero] at H
      have H2 : (2:ℂ)*deriv A 0=0 := by linear_combination H
      exact (mul_eq_zero.mp H2).resolve_left (by norm_num)
    exact LegendreODEGrowth.eq_zero_of_initial_zero
      (ActualSplitRayMoments.basis_contDiff_rayPeriod B k hk) (B.lam k)
      (ActualSplitRayMomentODE.basis_rayPeriod_ode B k hk) (hzero.mpr hL) hd

/-- Exact actual even diagonal-orbit asymptotic, normalized by c^-1 rather than c^-3. -/
theorem tendsto_diagonal (hk : B.parity k=1) :
    Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      orbitPeriod χ 1 (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
        (1/(4*Real.pi*c^2)) (diagonal (q:=q))) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*star (rayPeriod
        (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) 0))) := by
  apply (ActualEvenGaussianRay.tendsto_ray B k hk).congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc0 : 0<c := hc
  rw [(TernaryThetaRamifiedEvenSplitPeriod.actual_orbit_eq χ (B.vector k) (B.lam k)
    (B.he k) (B.e k).property _ (by positivity)).2]
  rfl

/-- The literal even-character original central value is the leading coefficient. -/
theorem tendsto_diagonal_central (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
      orbitPeriod χ 1 (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
        (1/(4*Real.pi*c^2)) (diagonal (q:=q))) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.pi:ℂ)*star ((OriginalHeckeCoefficients.coefficient χ (B.vector k)
        (B.lam k) (B.he k) 1/2)*SelectedGammaUncompletion.gammaPair false
          (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*B.central k))) := by
  have H := tendsto_diagonal B k hk
  rw [TernaryThetaRamifiedEvenSplitPeriod.actual_ray_zero χ (B.vector k) (B.lam k) (B.he k),
    OriginalEvenCentralPeriod.basis_period B k hk hχ hρ] at H
  exact H

/-- This equivalence concerns the actual diagonal orbit, with no cancellation assumption
about the complete theta coefficient or a central sign inference. -/
theorem diagonal_zero_iff (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    (∀v : ℝ,0<v → orbitPeriod χ 1
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) v (diagonal (q:=q))=0) ↔
      B.central k=0 := by
  constructor
  · intro hz
    have H := tendsto_diagonal B k hk
    have Hzero : Tendsto (fun c : ℝ=>((c⁻¹*Real.exp (1/(2*c^2)):ℝ):ℂ)*
        orbitPeriod χ 1 (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
          (1/(4*Real.pi*c^2)) (diagonal (q:=q))) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc0 : 0<c := hc
      rw [hz _ (by positivity),mul_zero]
    have he := tendsto_nhds_unique H Hzero
    have hsqrt : (Real.sqrt Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    exact (origin_zero_iff B k hk hχ hρ).mp (star_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hsqrt))
  · intro hL v hv
    rw [(TernaryThetaRamifiedEvenSplitPeriod.actual_orbit_eq χ (B.vector k) (B.lam k)
      (B.he k) (B.e k).property v hv).2]
    have hA := (ray_zero_iff B k hk hχ hρ).mpr hL
    simp only [hA,Pi.zero_apply,star_zero,mul_zero,integral_zero]

theorem exists_diagonal_nonzero_iff (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    (∃v : ℝ,0<v ∧ orbitPeriod χ 1
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) v (diagonal (q:=q))≠0) ↔
      B.central k≠0 := by
  classical
  rw [←not_iff_not]
  simp only [not_exists,not_and,not_not]
  exact diagonal_zero_iff B k hk hχ hρ

end DirichletWeylBound.ActualEvenSplitGaussianAsymptotic
