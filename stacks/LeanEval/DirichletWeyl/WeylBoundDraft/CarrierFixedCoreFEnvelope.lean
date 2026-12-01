module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPhysicalCoreFEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierFixedCoreFEnvelope
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- The actual root cutoff has fixed compact logarithmic support. -/
lemma log_support {d D lo hi : ℝ} (hd : 0<d) (hD : 0<D) (hlo : 0<lo) (hhi : 0<hi) :
    ∃a b : ℝ,a<b ∧ Function.support (ResidualScalarCutoff.cutoff d (2*D) lo hi)⊆
      Icc (Real.exp a) (Real.exp b) := by
  let A := ResidualScalarCutoff.lower d lo
  let B := ResidualScalarCutoff.upper (2*D) hi
  have hA : 0<A := ResidualScalarCutoff.lower_pos hd hlo
  have hB : 0<B := ResidualScalarCutoff.upper_pos (by positivity) hhi
  refine ⟨Real.log (A/2),Real.log (2*B+A),Real.log_lt_log (by positivity) (by linarith),?_⟩
  rw [Real.exp_log (by positivity : 0<A/2),Real.exp_log (by positivity : 0<2*B+A)]
  intro v hv
  have hh := PositiveIntervalCutoff.support hA hB hv
  exact ⟨hh.1,hh.2.trans (by linarith)⟩

/-- Genuine core F with precisely the scalar cutoff used in the original phase/Mellin identity. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤1 → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,∀y : ℝ,
    (1+‖t‖)^N*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  obtain ⟨a₀,a₁,ha,hηs⟩ := log_support hd (hd.trans_le hdD) hlo hhi
  exact CarrierPhysicalCoreFEnvelope.exists_bound F (ResidualScalarCutoff.contDiff d (2*D) lo hi)
    ha hηs hψ hd hdD hδ hψs ρ hS N j l m

end DirichletWeylBound.CarrierFixedCoreFEnvelope
