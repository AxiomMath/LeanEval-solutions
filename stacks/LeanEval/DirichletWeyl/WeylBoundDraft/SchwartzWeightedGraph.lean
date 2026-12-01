module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzWeightedL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCompactGraph

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzWeightedGraph
open Complex MeasureTheory Filter SchwartzCompactCutoff SchwartzWeightedL2 SchwartzAngularEnergy
open ScalarSchwartzOperator
open scoped Topology

/-- The actual weighted angular map is continuous for the zeroth and eighth original L2 jets. -/
lemma tendsto_of_jets (f : ℕ→SchwartzMap ℝ ℂ) (g : SchwartzMap ℝ ℂ)
    (h0 : Tendsto (fun n=>(f n).toLp 2 volume) atTop (𝓝 (g.toLp 2 volume)))
    (h8 : Tendsto (fun n=>(jet 8 (f n)).toLp 2 volume) atTop (𝓝 ((jet 8 g).toLp 2 volume))) :
    Tendsto (fun n=>value (f n)) atTop (𝓝 (value g)) := by
  have h0 := (h0.sub (tendsto_const_nhds (x:=g.toLp 2 volume))).norm.pow 2
  have h8 := (h8.sub (tendsto_const_nhds (x:=(jet 8 g).toLp 2 volume))).norm.pow 2
  simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h0 h8
  have hb := (h0.add h8).const_mul ((2:ℝ)^16*(2*Real.pi))
  simp only [zero_add,mul_zero] at hb
  have hn : Tendsto (fun n=>‖value (f n-g)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>sq_nonneg _) _ hb
    intro n
    rw [norm_value_sq]
    simpa only [jet_sub,toLp_sub] using energy_le (f n-g)
  have he (n : ℕ) : value (f n-g)=value (f n)-value g := linear.map_sub (f n) g
  simp_rw [he] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hn.sqrt

lemma jet_lap (k : ℕ) (c : ℝ) (g : SchwartzMap ℝ ℂ) : jet k (lap c g)=lap c (jet k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jet,ih,lap]
    change (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap ℝ ℂ) (1:ℝ))
      (-FourierLogLaplacian.D (FourierLogLaplacian.D (jet k g))+(c:ℂ) • jet k g)=_
    rw [map_add,map_neg,map_smul]
    rfl

lemma tendsto_jet_lap_approx (k : ℕ) (c : ℝ) (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>(jet k (lap c (approx g n).val)).toLp 2 volume) atTop
      (𝓝 ((jet k (lap c g)).toLp 2 volume)) := by
  simp only [jet_lap,toLp_lap]
  exact (SchwartzCompactGraph.tendsto_jet (k+2) g).neg.add
    ((SchwartzCompactGraph.tendsto_jet k g).const_smul (c:ℂ))

/-- Genuine differentiated compact approximants converge in the Fourier-weighted norm. -/
lemma tendsto_weighted_lap (c : ℝ) (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>value (lap c (approx g n).val)) atTop (𝓝 (value (lap c g))) :=
  tendsto_of_jets _ _ (tendsto_jet_lap_approx 0 c g) (tendsto_jet_lap_approx 8 c g)

end DirichletWeylBound.SchwartzWeightedGraph
