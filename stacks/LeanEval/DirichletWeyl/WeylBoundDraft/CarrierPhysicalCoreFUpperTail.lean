module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformUpperTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreScalarCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCutoffMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierPhysicalCoreFUpperTail
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- Arbitrary upper-frequency saving for the literal physically retained core.
The physical cutoff mass contributes its honest radius T/exp u. -/
theorem exists_bound {Q : Type*} (F : UniformLogProfileFamily Q)
    {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hηs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁))
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N A j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : Q,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,∀y : ℝ,
    4*Real.pi*Real.exp u₁*(T^2/Real.exp u)≤|y| →
    (1+‖t‖)^N*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) η amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖≤
      C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*
        (1+2*Real.pi*(T^2/Real.exp u)+|y|)^(-(A:ℝ)) := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  obtain ⟨L,hL,hψb⟩ : ∃ L : ℝ, 0<L ∧ ∀ v : ℝ, ‖ψ v‖≤L := by
    obtain ⟨C,hC⟩ := (hψ.continuous.norm).bddAbove_range_of_hasCompactSupport hψc.norm
    exact ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun v =>
      (hC ⟨v,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformUpperTail.exists_bound F hη hu hηs ρ (-δ) δ hS N A j l m
  refine ⟨C*8*(L+1)*D,by have := hd.trans_le hdD;positivity,?_⟩
  intro p q χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hU hpar t y hy
  have hR : 0<T/Real.exp u := by positivity
  have hk := smooth hψ d D (T/Real.exp u)
  have hkc : HasCompactSupport (physical ψ d D (T/Real.exp u)) := hψc.mul_right
  have hsupp := tsupport_bounds hd hdD hR hψs
  have hκs : Function.support (physical ψ d D (T/Real.exp u))⊆Icc (-δ) δ := by
    intro v hv;exact abs_le.mp (hsupp (subset_closure hv)).2.2
  have hκball : Function.support (physical ψ d D (T/Real.exp u))⊆Icc (-(2*D*(T/Real.exp u))) (2*D*(T/Real.exp u)) := by
    intro v hv;exact abs_le.mp (hsupp (subset_closure hv)).2.1
  have habs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have hnorm : |2*Real.pi*σ*(T^2/Real.exp u)|=2*Real.pi*(T^2/Real.exp u) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,
      habs,abs_of_nonneg (by positivity),mul_one]
  have hP : 1≤|2*Real.pi*σ*(T^2/Real.exp u)| := by rw [hnorm];nlinarith [Real.pi_gt_three]
  have hy' : 2*|2*Real.pi*σ*(T^2/Real.exp u)| *Real.exp u₁≤|y| := by
    rw [hnorm];convert hy using 1;ring
  have hh := hb p _ hk hkc hκs χ amp _ ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ y a hP hy'
    (by positivity) hσ (by norm_num) hΔ hDT hbt hpar t
  rw [hnorm] at hh
  have hmass := CompactCutoffMass.bound hk.continuous hkc (by have := hd.trans_le hdD;positivity : 0≤2*D*(T/Real.exp u)) hκball
    (CarrierCoreVariation.norm_physical_core hL.le hψb d D (T/Real.exp u))
  apply hh.trans
  calc
    _ ≤ C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)*(2*(2*L)*(2*D*(T/Real.exp u)))*
        (1+2*Real.pi*(T^2/Real.exp u)+|y|)^(-(A:ℝ)) := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show L≤L+1 by linarith)
        (show 0≤C*8*D*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*
          (1+2*Real.pi*(T^2/Real.exp u)+|y|)^(-(A:ℝ)) by have := hd.trans_le hdD;positivity)
      exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))

end DirichletWeylBound.CarrierPhysicalCoreFUpperTail
