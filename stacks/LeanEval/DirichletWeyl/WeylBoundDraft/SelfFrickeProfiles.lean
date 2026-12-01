module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeHorizontalDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelfFrickeProfiles
open Complex UpperHalfPlane Set Filter Asymptotics
open CompactEuclideanGreen CompactQuotientGreen
open scoped Topology ContDiff

/-- The actual physical imaginary-axis profile. -/
def axis (F : ℍ → ℂ) (y : ℝ) : ℂ := F (ofComplex (Complex.I*y))

/-- The actual physical horizontal derivative on the imaginary axis. -/
def horizontal (F : ℍ → ℂ) (y : ℝ) : ℂ := D (coord F) 1 (Complex.I*y)

/-- The correctly scaled derivative profile used for odd twisted reflection parity. -/
def oddAxis (F : ℍ → ℂ) (y : ℝ) : ℂ := (y:ℂ)*horizontal F y

lemma continuous_axis {F : ℍ → ℂ} (hF : Continuous F) : ContinuousOn (axis F) (Ioi 0) :=
  hF.comp_continuousOn continuousOn_ofComplex_I_mul

lemma continuous_horizontal {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) :
    ContinuousOn (horizontal F) (Ioi 0) := by
  apply (smoothOn_D hF 1).continuousOn.comp
    (show Continuous (fun y : ℝ => Complex.I*y) by fun_prop).continuousOn
  intro y hy
  simpa [CompactPoincareSeries.upper] using hy

lemma continuous_oddAxis {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) :
    ContinuousOn (oddAxis F) (Ioi 0) :=
  Complex.continuous_ofReal.continuousOn.mul (continuous_horizontal hF)

lemma rapid_oddAxis {F : ℍ → ℂ} {c : ℝ} (hc : 0<c)
    (hF : horizontal F =O[atTop] (fun y : ℝ => Real.exp (-c*y))) (r : ℝ) :
    oddAxis F =O[atTop] (fun y : ℝ => y^r) := by
  obtain ⟨C,_hC,hb⟩ := (MaassMellinProfile.rapid_of_exp hc hF (r-1)).exists_pos
  apply IsBigO.of_bound C
  filter_upwards [hb.bound,eventually_gt_atTop (0:ℝ)] with y hy hypos
  rw [oddAxis,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hypos]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hypos.le _)] at hy ⊢
  calc
    y*‖horizontal F y‖≤y*(C*y^(r-1)) := mul_le_mul_of_nonneg_left hy hypos.le
    _=C*y^r := by
      rw [mul_left_comm]
      congr 1
      calc
        y*y^(r-1)=y^(1:ℝ)*y^(r-1) := by rw [Real.rpow_one]
        _=y^r := by rw [←Real.rpow_add hypos]; congr 1; ring

lemma D_const_mul {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (c : ℂ)
    (x y : ℝ) (hy : 0<y) :
    D (coord (fun z => c*F z)) 1 (⟨x,y⟩:ℂ)=c*D (coord F) 1 (⟨x,y⟩:ℂ) := by
  have hs : ContDiffOn ℝ ∞ (coord (fun z => c*F z)) CompactPoincareSeries.upper :=
    contDiffOn_const.mul hF
  rw [FrickeHorizontalDerivative.D_horizontal hs x y hy,
    FrickeHorizontalDerivative.D_horizontal hF x y hy,deriv_const_mul_field]

variable {q : ℕ} [NeZero q]

/-- A genuine level-q² self-Fricke identity yields inversion at the actual Mellin scale Q=q. -/
lemma axis_inversion {F : ℍ → ℂ} {ε : ℂ}
    (hF : ∀ z, F (FrickeMatrix.W (q*q) • z)=ε*F z) {y : ℝ} (hy : 0<y) :
    axis F (1/((q:ℝ)^2*y))=ε*axis F y := by
  have h := hF (ofComplex (Complex.I*y))
  rw [FrickeImaginaryAxis.action hy] at h
  simpa only [axis,Nat.cast_mul,pow_two] using h

/-- The negative horizontal chain factor changes the self-Fricke sign for y*Dx. -/
lemma oddAxis_inversion {F : ℍ → ℂ} {ε : ℂ}
    (hs : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hF : ∀ z, F (FrickeMatrix.W (q*q) • z)=ε*F z) {y : ℝ} (hy : 0<y) :
    oddAxis F (1/((q:ℝ)^2*y))=(-ε)*oddAxis F y := by
  have h := FrickeHorizontalDerivative.D_mate (q := q*q) hs (fun z => (hF z).symm) hy
  have hz : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  rw [←hz,D_const_mul hs ε 0 y hy,hz,Complex.real_smul] at h
  simp only [Nat.cast_mul] at h
  change ((1/((q:ℝ)^2*y):ℝ):ℂ)*D (coord F) 1 (Complex.I*((1/((q:ℝ)^2*y):ℝ):ℂ))=
    (-ε)*((y:ℂ)*D (coord F) 1 (Complex.I*y))
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hy' : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
  push_cast at h ⊢
  simp only [pow_two] at h ⊢
  field_simp at h ⊢
  linear_combination h

end DirichletWeylBound.SelfFrickeProfiles
