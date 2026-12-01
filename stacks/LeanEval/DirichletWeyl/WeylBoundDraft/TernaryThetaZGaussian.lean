module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoercivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinateJets

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaZGaussian
open TernaryThetaCoordinates TernaryThetaCoordinateJets TernaryThetaMajorant Set

/-- Actual decaying part of the Gaussian in the global z chart. -/
def gaussian (p : ℝ×ℝ) (v : ℝ) (w : Fin 3→ℝ) : ℝ :=
  Real.exp (-(2*Real.pi*v)*logMajorant p w)

lemma norm_exp_jet (n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ n Real.exp x‖=Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)]

lemma exponent_contDiff (v : ℝ) (w : Fin 3→ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ×ℝ => -(2*Real.pi*v)*logMajorant p w) :=
  contDiff_const.mul (logMajorant_contDiff w)

/-- All z-chart derivatives retain Gaussian decay uniformly on compact parameter sets. -/
lemma compact_bound {K : Set (ℝ×ℝ)} (hK : IsCompact K) {δ V : ℝ} (hδ : 0<δ)
    (_hV : δ≤V) (n : ℕ) :
    ∃a C : ℝ,0<a ∧ 0<C ∧ ∀p∈K,∀v∈Icc δ V,∀w : Fin 3→ℝ,
      ‖iteratedFDeriv ℝ n (fun z => gaussian z v w) p‖≤
        C*(1+‖w‖)^(2*n)*Real.exp (-a*‖w‖^2) := by
  obtain ⟨c,hc,hcK⟩ := TernaryThetaCoercivity.compact_lower (hK.image continuous_logPoint)
  obtain ⟨B,hB,hBK⟩ := compact_jet_bound hK n
  let A := max 1 (2*Real.pi*V*B)
  have hA : 1≤A := le_max_left _ _
  have hAp : 0<A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨2*Real.pi*δ*c,(n.factorial:ℝ)*A^n,by positivity,by positivity,?_⟩
  intro p hp v hv w
  have hv0 : 0<v := lt_of_lt_of_le hδ hv.1
  let D := A*(1+‖w‖)^2
  have hD : 1≤D := one_le_mul_of_one_le_of_one_le hA
    (one_le_pow₀ (by linarith [norm_nonneg w] : 1≤1+‖w‖))
  have hjet (i : ℕ) (hi : 1 ≤ i) (hin : i≤n) :
      ‖iteratedFDeriv ℝ i (fun z : ℝ×ℝ => -(2*Real.pi*v)*logMajorant z w) p‖≤D^i := by
    rw [show (fun z : ℝ×ℝ => -(2*Real.pi*v)*logMajorant z w)=
      (fun z => (-(2*Real.pi*v)) • logMajorant z w) from rfl,
      iteratedFDeriv_const_smul_apply' (a:=-(2*Real.pi*v))
        ((logMajorant_contDiff w).contDiffAt.of_le (by simp)),norm_smul]
    rw [Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi*v)]
    have h1 := mul_le_mul_of_nonneg_left (hBK p hp i hin w)
      (show 0≤2*Real.pi*v by positivity)
    have h2 : 2*Real.pi*v*B≤A :=
      (by nlinarith [mul_le_mul_of_nonneg_right hv.2 (show 0≤2*Real.pi*B by positivity)] :
        2*Real.pi*v*B≤2*Real.pi*V*B).trans (le_max_right _ _)
    have h3 : 2*Real.pi*v*‖iteratedFDeriv ℝ i (fun z => logMajorant z w) p‖≤D := by
      calc
        _ ≤ 2*Real.pi*v*(B*‖w‖^2) := h1
        _ = (2*Real.pi*v*B)*‖w‖^2 := by ring
        _ ≤ A*‖w‖^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ D := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) hAp.le
    exact h3.trans (le_self_pow₀ hD (by omega))

  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp (exponent_contDiff v w)
    (n:=n) (by simp) p (C:=gaussian p v w) (D:=D)
    (fun i _ => (norm_exp_jet i (-(2*Real.pi*v)*logMajorant p w)).le) hjet
  have he : gaussian p v w≤Real.exp (-(2*Real.pi*δ*c)*‖w‖^2) := by
    apply Real.exp_le_exp.mpr
    have hl := hcK (logPoint p) ⟨p,hp,rfl⟩ w
    rw [majorant_logPoint] at hl
    have hR : 0≤logMajorant p w := by rw [←majorant_logPoint];exact nonneg _ _
    have h1 := mul_le_mul_of_nonneg_left hl (show 0≤2*Real.pi*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hv.1 hR
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤2*Real.pi by positivity)]
  calc
    _ ≤ (n.factorial:ℝ)*gaussian p v w*D^n := hcomp
    _ ≤ (n.factorial:ℝ)*Real.exp (-(2*Real.pi*δ*c)*‖w‖^2)*D^n := by gcongr
    _ = _ := by dsimp [D];rw [mul_pow,←pow_mul];ring

end DirichletWeylBound.TernaryThetaZGaussian
