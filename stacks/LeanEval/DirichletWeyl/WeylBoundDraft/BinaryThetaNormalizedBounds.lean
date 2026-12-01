module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaCompactDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaFEPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaNormalizedBounds
open Complex UpperHalfPlane Set Filter Topology
open BinaryThetaFEPair BinaryThetaDecay
variable (q : ℕ) [NeZero q]

lemma continuousAt_joint (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {x : ℝ} (hx : 0<x) :
    ContinuousAt (fun p : ℍ×ℝ=>normalized q A p.1 p.2) (z,x) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h := BinaryThetaSpatial.continuousAt_joint q A z (div_pos hx hq)
  exact ContinuousAt.comp (f:=fun p : ℍ×ℝ=>(p.1,p.2/q)) (x:=(z,x)) h (by fun_prop)

lemma continuous_spatial (A : (Fin 2→Fin q)→ℂ) {x : ℝ} (hx : 0<x) :
    Continuous (fun z : ℍ=>normalized q A z x) :=
  BinaryThetaSpatial.continuous_spatial q A (div_pos hx (by exact_mod_cast NeZero.pos q))

/-- A true uniform exponential tail for the original q-normalized theta family. -/
lemma compact_tail (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ C k : ℝ, 0≤C ∧ 0<k ∧ ∀ z∈K, ∀ x : ℝ, 1≤x →
      ‖normalized q A z x-zeroTerm q A‖≤C*Real.exp (-k*x) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  obtain ⟨C,k,hC,hk,h⟩ := BinaryThetaCompactDecay.compact_tail q A hK (one_div_pos.mpr hq)
  refine ⟨C,k/q,hC,div_pos hk hq,?_⟩
  intro z hz x hx
  have hb := h z hz (x/q) ((div_le_div_iff_of_pos_right hq).mpr hx)
  simpa only [normalized,show -(k/q)*x= -k*(x/q) by ring] using hb

end DirichletWeylBound.BinaryThetaNormalizedBounds
