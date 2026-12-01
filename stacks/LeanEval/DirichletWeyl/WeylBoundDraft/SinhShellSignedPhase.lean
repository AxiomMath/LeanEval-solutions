module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellMellinPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellSignedPhase
open SinhShellMellinPhase

/-- The original signed carrier plus the radius-zero regularized logarithmic Mellin phase. -/
def phase (b y r w : ℝ) : ℝ := -2*b*r*w+y*regular (r,w)

lemma smooth (b y r : ℝ) : ContDiff ℝ ∞ (phase b y r) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (smooth_regular.comp (contDiff_const.prodMk contDiff_id)))

lemma original {r w : ℝ}(hr : 0<r)(hw : 1/4≤w)(b y : ℝ) :
    SinhResidualPhase.phase (-b) y (r*w)=phase b y r w-2*y*Real.log r := by
  rw [SinhResidualPhase.phase,SinhShellMellinPhase.original hr hw]
  unfold phase
  ring

lemma derivative {r w : ℝ}(hw : 1/4<w)(b y : ℝ) :
    deriv (phase b y r) w=-2*b*r-y*kernel (r,w) := by
  have h := ((hasDerivAt_id w).const_mul (-2*b*r)).add
    ((hasDerivAt_regular (r:=r) hw).const_mul y)
  change HasDerivAt (phase b y r) ((-2*b*r)*1+y*(-kernel (r,w))) w at h
  convert h.deriv using 1
  ring

/-- Elementary lower bounds retain the actual sign of both original carriers. -/
lemma gap {K T r b y k : ℝ}(hK : 1≤K)(hT : 0≤T)(hr : 0≤r)(hb : |b|=T)
    (hk0 : 1/K≤k)(hk1 : k≤K)
    (hout : K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) :
    (T*r+|y|)/(4*K)≤|-2*b*r-y*k| := by
  have hK0 : 0<K := by linarith only [hK]
  have hk : 0<k := lt_of_lt_of_le (by positivity) hk0
  have hkk : 1≤k*K := (div_le_iff₀ hK0).mp hk0
  have hTr : 0≤T*r := mul_nonneg hT hr
  have ha : |2*b*r|=2*T*r := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hb,abs_of_nonneg hr]
  have hc : |y*k|=|y| *k := by rw [abs_mul,abs_of_pos hk]
  have he : |-2*b*r-y*k|=|2*b*r+y*k| := by
    rw [show -2*b*r-y*k=-(2*b*r+y*k) by ring,abs_neg]
  rw [he]
  apply (div_le_iff₀ (by positivity : 0<4*K)).mpr
  have hlo : 2*T*r-|y| *k≤|2*b*r+y*k| := by
    have h := abs_add_le (2*b*r+y*k) (-(y*k))
    rw [show (2*b*r+y*k)+ -(y*k)=2*b*r by ring,abs_neg,ha,hc] at h
    linarith only [h]
  have hhi : |y| *k-2*T*r≤|2*b*r+y*k| := by
    have h := abs_add_le (2*b*r+y*k) (-(2*b*r))
    rw [show (2*b*r+y*k)+ -(2*b*r)=y*k by ring,abs_neg,ha,hc] at h
    linarith only [h]
  rcases hout with hsmall|hlarge|hsign
  · have hy : |y|≤T*r := (le_mul_of_one_le_left (abs_nonneg y) hK).trans hsmall
    have hky := mul_le_mul_of_nonneg_left hk1 (abs_nonneg y)
    have hgap : T*r≤|2*b*r+y*k| := by nlinarith only [hlo,hsmall,hky]
    nlinarith only [hy,hgap,hK,abs_nonneg (2*b*r+y*k)]
  · have hy : T*r≤|y| := by nlinarith only [hlarge,hK,hTr]
    have hh := mul_le_mul_of_nonneg_right hhi hK0.le
    have hkY := mul_le_mul_of_nonneg_left hkk (abs_nonneg y)
    nlinarith only [hh,hkY,hlarge,hy]
  · have hadd : |2*b*r+y*k|=|2*b*r|+|y*k| := by
      rcases lt_trichotomy b 0 with hbn|hb0|hbp
      · have hy : y≤0 := nonpos_of_mul_nonneg_right hsign hbn
        have ha0 : 2*b*r≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hbn]) hr
        have hc0 : y*k≤0 := mul_nonpos_of_nonpos_of_nonneg hy hk.le
        rw [abs_of_nonpos (add_nonpos ha0 hc0),abs_of_nonpos ha0,abs_of_nonpos hc0]
        ring
      · subst b;simp
      · have hy : 0≤y := nonneg_of_mul_nonneg_right hsign hbp
        have ha0 : 0≤2*b*r := by positivity
        have hc0 : 0≤y*k := mul_nonneg hy hk.le
        rw [abs_of_nonneg (add_nonneg ha0 hc0),abs_of_nonneg ha0,abs_of_nonneg hc0]
    rw [hadd,ha,hc]
    have hkY := mul_le_mul_of_nonneg_left hkk (abs_nonneg y)
    have hKT := mul_le_mul_of_nonneg_right hK hTr
    nlinarith only [hkY,hKT,hTr,abs_nonneg y]

/-- The true derivative gap fails only on the opposite-sign frequency range |y| comparable to T*r. -/
theorem exists_gap : ∃K : ℝ,1≤K ∧ ∀T b y r : ℝ,
    0≤T → |b|=T → r∈Icc (0:ℝ) (1/2) →
    (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) → ∀w∈Icc (1/2:ℝ) 2,
      (T*r+|y|)/(4*K)≤|deriv (phase b y r) w| := by
  obtain ⟨K,hK,hb⟩ := exists_kernel_bounds
  refine ⟨K,hK,?_⟩
  intro T b y r hT hbt hr hout w hw
  rw [derivative (by linarith only [hw.1] : 1/4<w)]
  exact gap hK hT hr.1 hbt (hb r hr w hw).1 (hb r hr w hw).2 hout

end DirichletWeylBound.SinhShellSignedPhase
