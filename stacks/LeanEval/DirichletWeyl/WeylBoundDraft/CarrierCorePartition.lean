module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierDyadicPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierCorePartition
open CarrierDyadicPartition

def low (d : ℝ) (w : ℝ) : ℂ := cutoff (w/d)
def core (d D : ℝ) (w : ℝ) : ℂ := cutoff (w/D)-cutoff (w/d)
def high (D : ℝ) (w : ℝ) : ℂ := 1-cutoff (w/D)

lemma smooth_low (d : ℝ) : ContDiff ℝ ∞ (low d) := smooth_cutoff.comp (by fun_prop)
lemma smooth_core (d D : ℝ) : ContDiff ℝ ∞ (core d D) :=
  (smooth_cutoff.comp (show ContDiff ℝ ∞ (fun w : ℝ => w/D) by fun_prop)).sub (smooth_low d)
lemma smooth_high (D : ℝ) : ContDiff ℝ ∞ (high D) := contDiff_const.sub (smooth_low D)

lemma norm_cutoff (v : ℝ) : ‖cutoff v‖≤1 := by
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  unfold DyadicPartition.cutoff
  constructor <;> linarith [Real.smoothTransition.nonneg (2-v),Real.smoothTransition.nonneg (2- -v),
    Real.smoothTransition.le_one (2-v),Real.smoothTransition.le_one (2- -v)]

lemma norm_low (d w : ℝ) : ‖low d w‖≤1 := norm_cutoff _
lemma norm_core (d D w : ℝ) : ‖core d D w‖≤2 := by
  have h := norm_sub_le (cutoff (w/D)) (cutoff (w/d))
  dsimp [core]
  linarith [norm_cutoff (w/D),norm_cutoff (w/d)]
lemma norm_high (D w : ℝ) : ‖high D w‖≤2 := by
  have h := norm_sub_le (1:ℂ) (cutoff (w/D))
  norm_num at h
  dsimp [high]
  linarith [norm_cutoff (w/D)]

lemma identity (d D w : ℝ) : low d w+core d D w+high D w=1 := by
  unfold low core high
  ring

/-- Exact remainder split retaining the original annular core, valid even when part of the core
lies outside the fixed physical outer cutoff. -/
lemma remainder (ψ : ℝ → ℂ) (d D R v : ℝ) :
    1-core d D (v/R)=ψ v*low d (v/R)+ψ v*high D (v/R)+
      (1-ψ v)*(1-core d D (v/R)) := by
  unfold low core high
  ring

lemma core_zero_low {d D w : ℝ} (hd : 0<d) (hdD : d≤D) (hw : |w|≤d) : core d D w=0 := by
  have hD : 0<D := hd.trans_le hdD
  unfold core
  rw [cutoff_one,cutoff_one,sub_self]
  · rw [abs_div,abs_of_pos hd]
    exact (div_le_one hd).mpr hw
  · rw [abs_div,abs_of_pos hD]
    exact (div_le_one hD).mpr (hw.trans hdD)

lemma core_zero_high {d D w : ℝ} (hd : 0<d) (hdD : d≤D) (hw : 2*D≤|w|) : core d D w=0 := by
  have hD : 0<D := hd.trans_le hdD
  unfold core
  rw [cutoff_zero,cutoff_zero,sub_self]
  · rw [abs_div,abs_of_pos hd]
    apply (le_div_iff₀ hd).mpr
    linarith
  · rw [abs_div,abs_of_pos hD]
    exact (le_div_iff₀ hD).mpr hw

/-- The actual varying exterior core-complement cutoff is uniformly bounded. -/
lemma exterior_bound {ψ : ℝ → ℂ} {L : ℝ} (hL : 0≤L) (hψ : ∀v,‖ψ v‖≤L)
    (d D R v : ℝ) : ‖(1-ψ v)*(1-core d D (v/R))‖≤(1+L)*3 := by
  have h₁ : ‖(1:ℂ)-ψ v‖≤1+L := by
    have h := norm_sub_le (1:ℂ) (ψ v)
    norm_num at h
    linarith [hψ v]
  have h₂ : ‖(1:ℂ)-core d D (v/R)‖≤3 := by
    have h := norm_sub_le (1:ℂ) (core d D (v/R))
    norm_num at h
    linarith [norm_core d D (v/R)]
  rw [norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (by linarith)

lemma smooth_exterior {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (d D R : ℝ) :
    ContDiff ℝ ∞ (fun v => (1-ψ v)*(1-core d D (v/R))) :=
  (contDiff_const.sub hψ).mul (contDiff_const.sub
    ((smooth_core d D).comp (by fun_prop)))

lemma exterior_zero {ψ : ℝ → ℂ} {δ : ℝ} (hψ : ∀v,|v|≤δ → ψ v=1)
    (d D R : ℝ) {v : ℝ} (hv : |v|<δ) : (1-ψ v)*(1-core d D (v/R))=0 := by
  rw [hψ v hv.le,sub_self,zero_mul]

end DirichletWeylBound.CarrierCorePartition
