module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ExtendedHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestWeightedStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowWideStrip
open Complex Set AFEWeightedLowSchwartz

lemma analytic {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) {z : ℂ} (hz : |z.im|<3/2) : AnalyticAt ℂ (weighted T χ j x) z :=
  (LowTestWeightedStrip.analytic T hz).mul (GL2ExtendedHolomorphy.analytic_weight χ j hj hx z hz)

lemma weighted_bound {q : ℕ} {T σ : ℝ} (hT : 0<T) (hσ : 0≤σ) (hσlt : σ<3/2)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) (N : ℕ) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤σ → (1+|z.re|)^N*‖weighted T χ j x z‖≤A := by
  obtain ⟨B,hB,hb⟩ := LowTestWeightedStrip.weighted_bound hT hσ hσlt (N+2*j)
  obtain ⟨C,hC,hc⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  refine ⟨C*x^(-2:ℝ)*B,by positivity,?_⟩
  intro z hz
  have hs : z∈GL2ExtendedWeightBound.closedStrip := by change |z.im|≤3/2;linarith
  have hw := hc χ z hs x hx
  change ‖GL2ComplexWeight.weight χ j z x‖≤_ at hw
  rw [weighted,norm_mul]
  calc
    _ ≤ (1+|z.re|)^N*(‖LowTestSchwartzPacket.weighted T z‖*
      (C*(1+|z.re|)^(2*j)*x^(-2:ℝ))) := by gcongr
    _ = (C*x^(-2:ℝ))*((1+|z.re|)^(N+2*j)*‖LowTestSchwartzPacket.weighted T z‖) := by
      rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb z hz) (by positivity)

lemma inverse_square_bound {q : ℕ} {T σ : ℝ} (hT : 0<T) (hσ : 0≤σ) (hσlt : σ<3/2)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤σ → ‖weighted T χ j x z‖≤A/(1+|z.re|)^2 := by
  obtain ⟨A,hA,hb⟩ := weighted_bound hT hσ hσlt χ j hj hx 2
  refine ⟨A,hA,fun z hz => (le_div_iff₀ (by positivity)).mpr ?_⟩
  simpa only [mul_comm] using hb z hz

lemma weighted_even {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) (z : ℂ) :
    weighted T χ j x (-z)=weighted T χ j x z := by
  rw [weighted,LowTestSchwartzPacket.weighted_even,GL2ComplexWeight.weight_neg]
  rfl

lemma weighted_zero {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) :
    weighted T χ j x 0=0 := by rw [weighted,LowTestSchwartzPacket.weighted_zero,zero_mul]
lemma weighted_I {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) :
    weighted T χ j x I=0 := by rw [weighted,LowTestWeightedStrip.weighted_I,zero_mul]
lemma weighted_neg_I {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) :
    weighted T χ j x (-I)=0 := by rw [weighted_even,weighted_I]

end DirichletWeylBound.AFEWeightedLowWideStrip
