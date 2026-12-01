module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseChart
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StationaryCompactFrequency
open Real Set
open GaussianTransverseChart AdmissibleShortResidualPhase

/-- A fixed box for the base normalized frequencies. -/
def baseBox (B V : ℝ) : Set (Fin 3→ℝ) :=
  Icc (fun _=>1/(8*B)) (fun _=>8*B*Real.cosh V)

/-- A slightly larger box controls the moving physical parameters at every support point. -/
def scaledBox (B V : ℝ) : Set (Fin 3→ℝ) :=
  Icc (fun _=>1/(8*B^2)) (fun _=>8*B^2*Real.cosh V)

lemma compact_baseBox (B V : ℝ) : IsCompact (baseBox B V) := isCompact_Icc
lemma compact_scaledBox (B V : ℝ) : IsCompact (scaledBox B V) := isCompact_Icc

/-- Logarithmic support is stated using its actual positive physical coordinates. -/
def InScaleBox (B : ℝ) (z : AdmissibleShortTransverseGeometry.Space) : Prop :=
  ∀i : Fin 3,1/B≤Real.exp (-z i.castSucc) ∧ Real.exp (-z i.castSucc)≤B

/-- A nonzero literal stationary partition forces the base point into one fixed compact box. -/
lemma base_mem_of_theta_ne_zero {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} {z : AdmissibleShortTransverseGeometry.Space} {v : ℝ}
    (hz : InScaleBox B z) (hv : |v|≤V)
    (hθ : StationaryFrequencyCutoff.theta (moving (scaled a z) v)≠0) :
    a∈baseBox B V := by
  have hB0 : 0<B := by linarith
  have hc : 0<Real.cosh v := Real.cosh_pos _
  have hcv : Real.cosh v≤Real.cosh V := Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hV] using hv)
  have h := StationaryFrequencyCutoff.support_theta hθ
  have bounds (i : Fin 3) : 1/(8*B)≤a i ∧ a i≤8*B*Real.cosh V := by
    have hlo : (1/8:ℝ)*Real.cosh v≤a i*Real.exp (-z i.castSucc) :=
      (le_div_iff₀ hc).mp (h.1 i)
    have hhi : a i*Real.exp (-z i.castSucc)≤8*Real.cosh v :=
      (div_le_iff₀ hc).mp (h.2 i)
    have ha : 0≤a i := by
      have hp : 0<a i*Real.exp (-z i.castSucc) := lt_of_lt_of_le (by positivity) hlo
      exact (pos_of_mul_pos_left hp (Real.exp_pos _).le).le
    have he := hz i
    constructor
    · apply (div_le_iff₀ (by positivity : 0<8*B)).mpr
      have hmul := mul_le_mul_of_nonneg_left he.2 ha
      nlinarith [Real.one_le_cosh v]
    · have hmul := mul_le_mul_of_nonneg_left he.1 ha
      have hdiv : a i/B≤8*Real.cosh V := by
        calc
          a i/B=a i*(1/B) := by ring
          _ ≤ a i*Real.exp (-z i.castSucc) := hmul
          _ ≤ 8*Real.cosh v := hhi
          _ ≤ 8*Real.cosh V := by gcongr
      have := (div_le_iff₀ hB0).mp hdiv
      nlinarith
  exact ⟨fun i=>(bounds i).1,fun i=>(bounds i).2⟩

/-- The compact frequency premise is then valid at every point of the logarithmic support. -/
lemma scaled_mem {B V : ℝ} (hB : 1≤B) {a : Fin 3→ℝ}
    (ha : a∈baseBox B V) {z : AdmissibleShortTransverseGeometry.Space}
    (hz : InScaleBox B z) : scaled a z∈scaledBox B V := by
  have hB0 : 0<B := by linarith
  constructor
  · intro i
    change 1/(8*B^2)≤a i*Real.exp (-z i.castSucc)
    calc
      _ = (1/(8*B))*(1/B) := by field_simp
      _ ≤ a i*Real.exp (-z i.castSucc) :=
        mul_le_mul (ha.1 i) (hz i).1 (by positivity) ((show 0≤1/(8*B) by positivity).trans (ha.1 i))
  · intro i
    change a i*Real.exp (-z i.castSucc)≤8*B^2*Real.cosh V
    calc
      _ ≤ (8*B*Real.cosh V)*B :=
        mul_le_mul (ha.2 i) (hz i).2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

lemma theta_zero_of_notMem {B V : ℝ} (hB : 1≤B) (hV : 0≤V)
    {a : Fin 3→ℝ} (ha : a∉baseBox B V)
    {z : AdmissibleShortTransverseGeometry.Space} {v : ℝ}
    (hz : InScaleBox B z) (hv : |v|≤V) :
    StationaryFrequencyCutoff.theta (moving (scaled a z) v)=0 := by
  by_contra h
  exact ha (base_mem_of_theta_ne_zero hB hV hz hv h)

/-- Every fixed compact logarithmic support has a fixed positive scale box. -/
lemma exists_scaleBox {K : Set AdmissibleShortTransverseGeometry.Space} (hK : IsCompact K) :
    ∃B : ℝ,1≤B ∧ ∀z∈K,InScaleBox B z := by
  obtain ⟨R,hR,hb⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨Real.exp R,(Real.one_le_exp_iff.mpr hR.le),?_⟩
  intro z hz i
  have hi : |z i.castSucc|≤R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z i.castSucc).trans (hb z hz)
  constructor
  · rw [one_div,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hi).2])
  · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hi).1])

end DirichletWeylBound.StationaryCompactFrequency
