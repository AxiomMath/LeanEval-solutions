module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShellJoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicShellSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierIntegralLinearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicExteriorJets
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseIntegralJets CarrierDyadicPartition

/-- The full actual compact-v exterior has genuine logarithmic jets at the parabolic radius. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P){A : Set (Fin 3→ℝ)}(hA : IsCompact A)
    {ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ){δ : ℝ}(hδ : δ≤1/4)(hψs : Function.support ψ⊆Icc (-δ) δ)
    {α β γ D : ℝ}(hα : 0<α)(hβ : 0<β)(hγ : 0≤γ)(hD : 1≤D)(hDhigh : 4≤CarrierSlopeBounds.lower α*D)
    (k j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀a₀ : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀X σ s T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<X → 0<T → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*X →
    (∀z∈tsupport (F.value a₀),0≤u+z 3 ∧ scaled a z∈A) →
    (∀z∈F.supportSet,α*X≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*X) → ∀z : Space,
    ‖iteratedFDeriv ℝ k (integrated χ j l m (F.value a₀)
      (fun v=>ψ v*(1-cutoff (v/(D*CarrierParabolicScale.radius T X)))) σ s T Δ b u r₁ r₂ x a) z‖≤
      C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T X := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  obtain ⟨C,hC,hb⟩ := CarrierHighShellJoint.exists_bound F hA hψ hψc smooth_window support_window tsupport_window_inner hα hβ hγ k j l m
  refine ⟨C,hC,?_⟩
  intro a₀ q χ X σ s T Δ b u r₁ r₂ x a hX hT hσ hs hΔ hDT hbt hx hpar hξ z
  let R := CarrierParabolicScale.radius T X
  have hR : 0<R := CarrierParabolicScale.positive hT hX
  have hquad : 1≤X*R^2 := CarrierParabolicScale.quadratic_lower hT.le hX
  have hTX : T≤X*R := by
    dsimp [R,CarrierParabolicScale.radius]
    rw [mul_div_cancel₀ _ hX.ne']
    linarith [Real.sqrt_nonneg X]
  have hDp : 0<D := by linarith
  have hbase : 0<D*R := by positivity
  have hDT' : Δ≤T := by nlinarith
  let cutoff₀ := fun v=>ψ v*(1-cutoff (v/(D*R)))
  by_cases hz : z∈F.supportSet
  swap
  · have hzero : iteratedFDeriv ℝ k (integrated χ j l m (F.value a₀) cutoff₀ σ s T Δ b u r₁ r₂ x a) z=0 := by
      by_contra hn
      apply hz
      apply F.support a₀
      apply closure_minimal (support_integrated_subset χ j l m (F.value a₀) cutoff₀ σ s T Δ b u r₁ r₂ x a) (isClosed_tsupport _)
      exact support_iteratedFDeriv_subset k hn
    change ‖iteratedFDeriv ℝ k (integrated χ j l m (F.value a₀) cutoff₀ σ s T Δ b u r₁ r₂ x a) z‖≤_
    rw [hzero,norm_zero]
    positivity
  have hp (i : ℕ) :
      ‖iteratedFDeriv ℝ k (integrated χ j l m (F.value a₀) (fun v=>ψ v*piece (D*R) i v) σ s T Δ b u r₁ r₂ x a) z‖≤
      C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ)*radius (D*R) i/(X*(radius (D*R) i)^2)^2 := by
    have hr : 0<radius (D*R) i := by unfold radius;positivity
    by_cases hlarge : 2*δ≤radius (D*R) i
    · rw [large_piece_zero hbase i hlarge ψ hψs]
      have hz0 : integrated χ j l m (F.value a₀) 0 σ s T Δ b u r₁ r₂ x a=0 := by
        funext z
        simp only [integrated,joint,Pi.zero_apply,zero_mul,integral_zero]
      rw [hz0]
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      positivity
    · have hrh : radius (D*R) i≤1/2 := by linarith
      have hi : (1:ℝ)≤2^i := one_le_pow₀ (by norm_num)
      have hrad : 2*D*R≤radius (D*R) i := by
        unfold radius
        nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0≤2*(D*R))]
      have hRr : R≤radius (D*R) i := by nlinarith
      have hXR : 1≤X*(radius (D*R) i)^2 := hquad.trans (by gcongr)
      have hL : 0≤CarrierSlopeBounds.lower α := (CarrierSlopeBounds.lower_pos hα).le
      have hhigh : 4*T≤(CarrierSlopeBounds.lower α/2)*(X*radius (D*R) i) := by
        have h₁ := mul_le_mul_of_nonneg_right hDhigh hT.le
        have h₂ := mul_le_mul_of_nonneg_left hTX (show 0≤CarrierSlopeBounds.lower α*D by positivity)
        have h₃ := mul_le_mul_of_nonneg_left hrad (show 0≤CarrierSlopeBounds.lower α*X by positivity)
        nlinarith
      simpa only [piece] using hb a₀ χ (radius (D*R) i) X σ s T Δ b u r₁ r₂ x a hr hrh hX hXR hσ hs hΔ hDT hbt hx hhigh hpar hξ z hz
  obtain ⟨N,hN⟩ := exists_nat_gt (δ/(D*R))
  have hN' : (N:ℝ)≤2^N := by exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  have hcover : δ≤D*R*2^N := by have := (div_lt_iff₀ hbase).mp (hN.trans_le hN');nlinarith
  have he : cutoff₀=fun v=>∑i∈Finset.range N,ψ v*piece (D*R) i v := funext (compact_partition hbase N hcover ψ hψs)
  have hκ (i : ℕ) : ContDiff ℝ ∞ (fun v=>ψ v*piece (D*R) i v) :=
    hψ.mul (smooth_window.comp (by fun_prop : ContDiff ℝ ∞ (fun v : ℝ=>v/radius (D*R) i)))
  have hc (i : ℕ) : HasCompactSupport (fun v=>ψ v*piece (D*R) i v) := hψc.mul_right
  change ‖iteratedFDeriv ℝ k (integrated χ j l m (F.value a₀) cutoff₀ σ s T Δ b u r₁ r₂ x a) z‖≤_
  rw [he]
  apply (CarrierIntegralLinearity.norm_jet_sum_le (Finset.range N) χ j l m (F.smooth a₀)
    (fun i v=>ψ v*piece (D*R) i v) (fun i _=>hκ i) (fun i _=>hc i) σ hs hΔ hDT' hbt.le u r₁ r₂ x a k z).trans
  calc
    _ ≤ ∑i∈Finset.range N,C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ)*radius (D*R) i/(X*(radius (D*R) i)^2)^2 := Finset.sum_le_sum (fun i _=>hp i)
    _ = (C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ))*(∑i∈Finset.range N,radius (D*R) i/(X*(radius (D*R) i)^2)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (C*Δ^(2*k+2)*(Real.exp u)^(-3/2:ℝ))*(R/D) :=
      mul_le_mul_of_nonneg_left (CarrierParabolicShellSum.sum hX hR hD hquad N) (by positivity)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (div_le_self hR.le hD) (by positivity)

end DirichletWeylBound.CarrierParabolicExteriorJets
