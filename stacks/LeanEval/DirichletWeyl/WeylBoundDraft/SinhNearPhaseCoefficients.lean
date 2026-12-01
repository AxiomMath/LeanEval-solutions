module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearLogPhaseIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhNearPhaseCoefficients
open Complex Real Set ProductMellin
open scoped ContDiff

/-- Smooth positive extension only outside the original fixed spatial support. -/
def height (u : Space 3) : ℝ := Real.sqrt
  (RescaledMinusJets.coord 0 u*RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u)

lemma smooth_height : ContDiff ℝ ∞ height :=
  (((RescaledMinusJets.contDiff_coord 0).mul (RescaledMinusJets.contDiff_coord 1)).mul
    (RescaledMinusJets.contDiff_coord 2)).sqrt (fun u=>(mul_pos
      (mul_pos (RescaledMinusJets.coord_pos 0 u) (RescaledMinusJets.coord_pos 1 u))
      (RescaledMinusJets.coord_pos 2 u)).ne')

lemma height_eq {u : Space 3} (hu : DyadicRescale.profile u≠0) : height u=TriplePhaseGeometry.height u := by
  simp only [height,RescaledMinusJets.coord_eq hu,TriplePhaseGeometry.height]

def coefficients (s R c : ℝ) (m : Fin 3→ℝ) (u : Space 3) : Fin 5→ℝ :=
  ![m 0*u 0,m 1*u 1,m 2*u 2,s*R*height u,c]

lemma smooth_coefficients (s R c : ℝ) (m : Fin 3→ℝ) : ContDiff ℝ ∞ (coefficients s R c m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp only [coefficients]
  all_goals first | exact contDiff_const | exact contDiff_const.mul (ProductMellin.contDiff_coordinate _) | exact contDiff_const.mul smooth_height

lemma coefficients_eq {u : Space 3} (hu : DyadicRescale.profile u≠0) (s R c : ℝ) (m : Fin 3→ℝ) :
    coefficients s R c m u=SinhNearLogPhaseIdentity.coefficients s R c m u := by
  simp only [coefficients,SinhNearLogPhaseIdentity.coefficients,height_eq hu]

/-- One explicit size dominates the original spatial and compensation coefficients. -/
def scale (R c : ℝ) (m : Fin 3→ℝ) : ℝ := 1+3*R+2*(∑i,|m i|)+|c|

lemma scale_pos {R : ℝ} (hR : 0<R) (c : ℝ) (m : Fin 3→ℝ) : 0<scale R c m := by
  unfold scale
  positivity

lemma radius_le_scale {R : ℝ} (hR : 0<R) (c : ℝ) (m : Fin 3→ℝ) : R≤scale R c m := by
  unfold scale
  have hs : 0≤∑i,|m i| := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  nlinarith [abs_nonneg c]

lemma coefficient_bound {s R : ℝ} (hs : s^2=1) (hR : 0<R) (c : ℝ) (m : Fin 3→ℝ)
    {u : Space 3} (hu : DyadicRescale.profile u≠0) : ∀i,|coefficients s R c m u i|≤scale R c m := by
  have hb := RescaledMinusJets.profile_support hu
  have hu0 : 0≤u 0 := by linarith [(hb 0).1]
  have hu1 : 0≤u 1 := by linarith [(hb 1).1]
  have hu2 : 0≤u 2 := by linarith [(hb 2).1]
  have hprod : u 0*u 1*u 2≤8 := by calc
    _ ≤ (2:ℝ)*2*2 := by gcongr <;> exact (hb _).2
    _ = 8 := by norm_num
  have hheight : |height u|≤3 := by
    rw [height_eq hu,TriplePhaseGeometry.height,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := Real.sq_sqrt (mul_nonneg (mul_nonneg hu0 hu1) hu2)
    have h0 := Real.sqrt_nonneg (u 0*u 1*u 2)
    nlinarith
  have hsum (i : Fin 3) : |m i|≤∑j,|m j| := Finset.single_le_sum (f:=fun j : Fin 3=>|m j|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
  have hsum0 : 0≤∑j,|m j| := Finset.sum_nonneg (fun j _=>abs_nonneg _)
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with he|he <;> rw [he] <;> norm_num
  have hm (i : Fin 3) : |m i*u i|≤scale R c m := by
    rw [abs_mul,abs_of_nonneg (show 0≤u i by linarith [(hb i).1])]
    apply (mul_le_mul_of_nonneg_left (hb i).2 (abs_nonneg _)).trans
    unfold scale
    nlinarith [hsum i,abs_nonneg c]
  have hr : |s*R*height u|≤scale R c m := by
    rw [abs_mul,abs_mul,hsabs,abs_of_pos hR,one_mul]
    apply (mul_le_mul_of_nonneg_left hheight hR.le).trans
    unfold scale
    nlinarith [abs_nonneg c]
  intro i
  fin_cases i <;> dsimp only [coefficients]
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hr
  · change |c|≤scale R c m
    unfold scale
    nlinarith
end DirichletWeylBound.SinhNearPhaseCoefficients
