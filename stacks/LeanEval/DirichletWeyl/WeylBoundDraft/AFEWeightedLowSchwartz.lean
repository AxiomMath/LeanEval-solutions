module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfStripSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2WideWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowSchwartz
open Complex Set
open scoped SchwartzMap

/-- Holomorphic continuation of the actual weighted low packet. -/
def complexPacket {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  LowTestSquareRootPacket.packet T z*GL2ComplexWeight.weight χ j z x

lemma complexPacket_real {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x t : ℝ) :
    complexPacket T χ j x (t:ℂ)=AFEWeightedLowPacket.packet T χ j x t := by
  rw [complexPacket,GL2ComplexWeight.weight_real,AFEWeightedLowPacket.packet]

def weighted {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  LowTestSchwartzPacket.weighted T z*GL2ComplexWeight.weight χ j z x

lemma analytic {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {x : ℝ} (hx : 0<x) {z : ℂ} (hz : |z.im|<1/2) : AnalyticAt ℂ (weighted T χ j x) z := by
  have hs : z∈GL2ComplexWeight.strip := by change |z.im|<1;linarith
  exact (LowTestSchwartzPacket.analytic T (by linarith)).mul
    ((GL2ComplexWeight.differentiableOn_weight χ j hj hx).analyticAt (GL2ComplexWeight.isOpen_strip.mem_nhds hs))

/-- A true closed-strip polynomial Gamma estimate is absorbed by the low-test Gaussian. -/
lemma weighted_bound {q : ℕ} {T : ℝ} (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) {x : ℝ} (hx : 0<x) (N : ℕ) :
    ∃A : ℝ,0≤A ∧ ∀z : ℂ,|z.im|≤1/2 → (1+|z.re|)^N*‖weighted T χ j x z‖≤A := by
  obtain ⟨B,hB,hb⟩ := LowTestSchwartzPacket.weighted_strip_bound hT (N+2*j)
  obtain ⟨C,hC,hc⟩ := GL2WideWeight.exists_scaledJet_bound j hj 0
  refine ⟨C*x^(-2:ℝ)*B,by positivity,?_⟩
  intro z hz
  have hs : z∈GL2WideWeight.closedStrip := by change |z.im|≤3/4;linarith
  have hw := hc χ z hs x hx
  change ‖GL2ComplexWeight.weight χ j z x‖≤_ at hw
  rw [weighted,norm_mul]
  calc
    _ ≤ (1+|z.re|)^N*(‖LowTestSchwartzPacket.weighted T z‖*
      (C*(1+|z.re|)^(2*j)*x^(-2:ℝ))) := by gcongr
    _ = (C*x^(-2:ℝ))*((1+|z.re|)^(N+2*j)*‖LowTestSchwartzPacket.weighted T z‖) := by
      rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb z (by linarith)) (by positivity)

/-- The genuine AFE-weighted KL density is Schwartz on the real spectral axis. -/
def profile {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : 𝓢(ℝ,ℂ) :=
  HalfStripSchwartz.of_weighted_strip (weighted T χ j x)
    (fun _ hz => analytic T χ j hj hx hz) (weighted_bound hT χ j hj hx)

lemma profile_apply {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (t : ℝ) :
    profile T hT χ j hj x hx t=AFEWeightedLowPacket.packet T χ j x t*(t*Real.sinh (Real.pi*t):ℝ) := by
  change weighted T χ j x (t:ℂ)=_
  simp only [weighted,LowTestSchwartzPacket.weighted,GL2ComplexWeight.weight_real,
    AFEWeightedLowPacket.packet,ofReal_mul,Complex.ofReal_sinh]
  ring

lemma profile_zero {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : profile T hT χ j hj x hx 0=0 := by
  rw [profile_apply];simp

end DirichletWeylBound.AFEWeightedLowSchwartz
