module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicExteriorRawJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierParabolicExteriorMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Genuine vertical spectrum decay of the original full parabolic exterior. -/
theorem exists_spectrum_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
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
    ∀t : Space,(1+‖t‖)^N*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖≤
      C*Δ^(2*N+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u) := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    CarrierParabolicExteriorRawJets.exists_mass_bound F ρ hA hψ hδ hψs hα hβ hγ hD hDhigh k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  refine ⟨(1+2*Real.pi)^N*4^N*(N+1 : ℕ)*B,by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
  dsimp only
  intro t
  let κ := fun v=>ψ v*(1-CarrierDyadicPartition.cutoff (v/(D*CarrierParabolicScale.radius T (Real.exp u))))
  have hκ : ContDiff ℝ ∞ κ := hψ.mul (contDiff_const.sub (CarrierDyadicPartition.smooth_cutoff.comp (by fun_prop)))
  have hκc : HasCompactSupport κ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs).mul_right
  have hΨ := F.smooth p
  have hΨc := F.compact_value p
  have hR := CarrierParabolicScale.positive hT (Real.exp_pos u)
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκ hκc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a
  have hj (k : ℕ) (hkN : k≤N) :
      (∫z : Space,‖iteratedFDeriv ℝ k (CompactLogMellin.weighted
        (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) ρ) z‖) ≤
      B*Δ^(2*N+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u) := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
    apply hh.trans
    gcongr
    exact hCB i
  have h := CompactLogMellin.vertical_bound hf hfc ρ N
    (by positivity : 0≤B*Δ^(2*N+2)*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u)) hj t
  exact h.trans_eq (by ring)

/-- Actual degree-four Mellin mass of the full compact exterior, with fixed twentieth Delta loss. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A){ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)
    {δ : ℝ}(hδ : δ≤1/4)(hψs : Function.support ψ⊆Icc (-δ) δ)
    {α β γ D : ℝ}(hα : 0<α)(hβ : 0<β)(hγ : 0≤γ)(hD : 1≤D)(hDhigh : 4≤CarrierSlopeBounds.lower α*D)
    (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀σ T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3∧scaled a z∈A) →
    (∀z∈F.supportSet,α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u) →
    let κ := fun v=>ψ v*(1-CarrierDyadicPartition.cutoff (v/(D*CarrierParabolicScale.radius T (Real.exp u))))
    Integrable (fun t : Space=>(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖)≤
      C*Δ^20*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u) := by
  obtain ⟨C,hC,hb⟩ := exists_spectrum_bound F ρ hA hψ hδ hψs hα hβ hγ hD hDhigh 9 j l m
  obtain ⟨J,hJ,hj⟩ := RapidVerticalMass.exists_bound ρ
  refine ⟨J*C,by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
  let κ := fun v=>ψ v*(1-CarrierDyadicPartition.cutoff (v/(D*CarrierParabolicScale.radius T (Real.exp u))))
  have hκ : ContDiff ℝ ∞ κ := hψ.mul (contDiff_const.sub (CarrierDyadicPartition.smooth_cutoff.comp (by fun_prop)))
  have hκc : HasCompactSupport κ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs).mul_right
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hκ hκc hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ σ T Δ b u r₁ r₂ x a
  have hR := CarrierParabolicScale.positive hT (Real.exp_pos u)
  obtain ⟨hi,hm⟩ := hj _ (CarrierTransverseRapidMass.continuous_spectrum hf hfc ρ).aestronglyMeasurable
    (C*Δ^20*(Real.exp u)^(-3/2:ℝ)*CarrierParabolicScale.radius T (Real.exp u)) (by positivity)
    (hb p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ)
  exact ⟨hi,hm.trans_eq (by ring)⟩

end DirichletWeylBound.CarrierParabolicExteriorMass
