module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshBareSpatial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff
namespace DirichletWeylBound.StationaryParameterGeometry
open CoupledPoissonWeight RescaledFourierProfile

def parameterBox : Set (Fin 3 → ℝ) := Icc (fun _ => -8) (fun _ => 8)

lemma compact_parameterBox : IsCompact parameterBox := isCompact_Icc

/-- The explicit critical point in unit spatial coordinates, as a function of four external parameters. -/
def critical (a : Fin 3 → ℝ) (z : FourSpace) : Space :=
  WithLp.toLp 2 ![a 1*a 2*z 1*z 2,a 0*a 2*z 0*z 2,a 0*a 1*z 0*z 1]

lemma contDiff_joint_critical : ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => critical p.2 p.1) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => p.2 1*p.2 2*p.1 1*p.1 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => p.2 0*p.2 2*p.1 0*p.1 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => p.2 0*p.2 1*p.1 0*p.1 1)
    fun_prop

lemma contDiff_critical (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (critical a) :=
  contDiff_joint_critical.comp (contDiff_id.prodMk contDiff_const)

/-- The genuine chain rule at the moving critical point, uniform over a compact frequency box. -/
theorem exists_comp_bound (N : ℕ) : ∃ D : ℝ, 0<D ∧
    ∀ (f : Space → ℂ), ContDiff ℝ ∞ f → ∀ B : ℝ, 0≤B →
      (∀ j≤N, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ∀ a ∈ parameterBox, ∀ j≤N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (fun z => f (critical a z)) z‖≤D*B := by
  obtain ⟨D,hD,hb⟩ := FourierProfileGeometry.exists_partial_bound contDiff_joint_critical
    FourierProfileGeometry.compact_box compact_parameterBox N
  refine ⟨(N.factorial : ℝ)*D^N,by positivity,?_⟩
  intro f hf B hB hfB a ha j hj z hz
  have h := norm_iteratedFDeriv_comp_le hf (contDiff_critical a) (n := j) (by simp) z
    (C := B) (D := D) (fun i hi => hfB i (hi.trans hj) _)
    (fun i hi hij => (hb i (hij.trans hj) a ha z hz).trans (by simpa using pow_le_pow_right₀ hD hi))
  apply h.trans
  calc
    _ = ((j.factorial : ℝ)*D^j)*B := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.StationaryParameterGeometry
