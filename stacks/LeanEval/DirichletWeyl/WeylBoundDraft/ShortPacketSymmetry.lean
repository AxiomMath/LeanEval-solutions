module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace DirichletWeylBound.ShortPacketSymmetry
open ShortPacketDensity ShortPacketEnvelope CoupledPlusInterior

lemma weight_deriv_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (r : ℕ) (hr : 1≤r)
    (k : ℕ) (t : ℝ) {y : ℝ} (hy : 0<y) :
    conj (iteratedDeriv k (GL2AFEWeight.weight χ r t) y)=iteratedDeriv k (GL2AFEWeight.weight χ r t) y := by
  induction k generalizing y with
  | zero => exact GL2AFEWeight.weight_conj χ r t hy
  | succ k ih =>
    have he : (fun y => conj (iteratedDeriv k (GL2AFEWeight.weight χ r t) y))=ᶠ[𝓝 y]
        iteratedDeriv k (GL2AFEWeight.weight χ r t) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact ih hz
    have hd := hasDerivAt_weight_deriv χ r hr k t hy
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hd
    have hc' := hc.deriv
    change deriv (fun y => conj (iteratedDeriv k (GL2AFEWeight.weight χ r t) y)) y=
      conj (iteratedDeriv (k+1) (GL2AFEWeight.weight χ r t) y) at hc'
    rw [he.deriv_eq,hd.deriv] at hc'
    exact hc'.symm

lemma scalar_conj (j : ℕ) (s T Δ b t : ℝ) : conj (scalar j s T Δ b t)=scalar j (-s) T Δ b t := by
  simp only [scalar,map_mul,map_pow,map_ofNat,conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 2
  ring

lemma phase_conj (s b v t : ℝ) : conj (phase s b v t)=phase (-s) b v t := by
  rw [phase,← Complex.exp_conj,phase]
  congr 1
  simp only [map_mul,conj_ofReal,Complex.conj_I,map_ofNat,Complex.ofReal_neg]
  ring

lemma integrand_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v t : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    conj (integrand χ j l m s T Δ b y₁ y₂ v t)=integrand χ j l m (-s) T Δ b y₁ y₂ v t := by
  simp only [ShortPacketEnvelope.integrand,map_mul,scalar_conj,phase_conj,
    weight_deriv_conj χ 1 (by norm_num) l t hy₁,weight_deriv_conj χ 2 (by norm_num) m t hy₂]

lemma jet_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    conj (jet χ j l m s T Δ b y₁ y₂ v)=jet χ j l m (-s) T Δ b y₁ y₂ v := by
  rw [jet,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => integrand_conj χ j l m s T Δ b v t hy₁ hy₂)

lemma normalizedJet_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    conj (normalizedJet χ j l m s T Δ b y₁ y₂ v)=normalizedJet χ j l m (-s) T Δ b y₁ y₂ v := by
  simp only [normalizedJet,map_mul,map_pow,conj_ofReal,jet_conj χ j l m s T Δ b v hy₁ hy₂]

lemma envelope_conj {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s T Δ b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    conj (envelope χ s T Δ b y₁ y₂ v)=envelope χ (-s) T Δ b y₁ y₂ v :=
  jet_conj χ 0 0 0 s T Δ b v hy₁ hy₂

end DirichletWeylBound.ShortPacketSymmetry
