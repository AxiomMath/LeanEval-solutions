module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinSpatialKernel
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PlaneJetSeries

open Set Filter EisensteinSpatialKernel
open scoped Topology ContDiff

variable {ι : Type*}

def upper : Set Plane := {p | 0 < p.2}

def HasSummableBandBounds (f : ι → ℕ → ℕ → Plane → ℂ) : Prop :=
  ∀ h k : ℕ, ∀ a b : ℝ, 0 < a → ∃ M : ι → ℝ, Summable M ∧
    ∀ i p, p.2∈Icc a b → ‖f i h k p‖ ≤ M i

def HasMixedDerivatives (f : ι → ℕ → ℕ → Plane → ℂ) : Prop :=
  ∀ i h k p, p∈upper → HasFDerivAt (f i h k)
    (gradient (f i (h+1) k p) (f i h (k+1) p)) p

def sumJet (f : ι → ℕ → ℕ → Plane → ℂ) (h k : ℕ) (p : Plane) : ℂ := ∑' i, f i h k p

lemma summable_norm {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (h k : ℕ) {p : Plane} (hp : p∈upper) : Summable (fun i => ‖f i h k p‖) := by
  obtain ⟨M,hM,hb⟩ := hf h k p.2 p.2 hp
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i p ⟨le_rfl,le_rfl⟩)

lemma norm_gradient_le (a b : ℂ) : ‖gradient a b‖ ≤ ‖a‖+‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [gradient_apply]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real]
  calc
    _ ≤ ‖v‖*‖a‖+‖v‖*‖b‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg _))
    _ = _ := by ring

lemma tsum_gradient {a b : ι → ℂ} (haN : Summable (fun i => ‖a i‖))
    (hbN : Summable (fun i => ‖b i‖)) :
    (∑' i, gradient (a i) (b i)) = gradient (∑' i, a i) (∑' i, b i) := by
  have ha := haN.of_norm
  have hb := hbN.of_norm
  have hm : Summable (fun i => gradient (a i) (b i)) :=
    (haN.add hbN).of_norm_bounded (fun i => norm_gradient_le (a i) (b i))
  apply ContinuousLinearMap.ext
  intro v
  have H := (ContinuousLinearMap.apply ℝ ℂ v).hasSum hm.hasSum
  have hv := H.tsum_eq
  simp only [ContinuousLinearMap.apply_apply] at hv
  rw [← hv,gradient_apply]
  simp_rw [gradient_apply]
  rw [(ha.mul_left _).tsum_add (hb.mul_left _),tsum_mul_left,tsum_mul_left]

/-- Actual Frechet differentiation of the infinite series on each open positive band. -/
lemma hasFDerivAt_sumJet {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (h k : ℕ) {p : Plane} (hp : p∈upper) :
    HasFDerivAt (sumJet f h k)
      (gradient (sumJet f (h+1) k p) (sumJet f h (k+1) p)) p := by
  have ha : 0 < p.2/2 := by exact half_pos hp
  obtain ⟨M,hM,hb⟩ := hf (h+1) k (p.2/2) (2*p.2) ha
  obtain ⟨N,hN,hc⟩ := hf h (k+1) (p.2/2) (2*p.2) ha
  let s : Set Plane := univ ×ˢ Ioo (p.2/2) (2*p.2)
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hconn : IsPreconnected s := (convex_univ.prod (convex_Ioo _ _)).isPreconnected
  have hsub : s ⊆ upper := fun q hq => ha.trans hq.2.1
  have hp' : p∈s := ⟨mem_univ _,by change p.2/2 < p.2 ∧ p.2 < 2*p.2; constructor <;> linarith [hp]⟩
  have H := hasFDerivAt_tsum_of_isPreconnected (hM.add hN) hs hconn
    (fun i q hq => hd i h k q (hsub hq))
    (fun i q hq => (norm_gradient_le _ _).trans
      (add_le_add (hb i q ⟨hq.2.1.le,hq.2.2.le⟩) (hc i q ⟨hq.2.1.le,hq.2.2.le⟩)))
    hp' (summable_norm hf h k hp).of_norm hp'
  rw [tsum_gradient (summable_norm hf (h+1) k hp)
    (summable_norm hf h (k+1) hp)] at H
  exact H

/-- All orders follow by the actual coordinate gradient recurrence. -/
theorem contDiffOn_sumJet {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (h k : ℕ) : ContDiffOn ℝ ∞ (sumJet f h k) upper := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing h k with
  | zero =>
    simp only [Nat.cast_zero,contDiffOn_zero]
    exact fun p hp => (hasFDerivAt_sumJet hf hd h k hp).continuousAt.continuousWithinAt
  | succ m ih =>
    have hs : IsOpen upper := isOpen_lt continuous_const continuous_snd
    rw [show ((m+1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞)+1 by simp]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn).mpr
    refine ⟨by simp,fun p => gradient (sumJet f (h+1) k p) (sumJet f h (k+1) p),?_,
      fun p hp => (hasFDerivAt_sumJet hf hd h k hp).hasFDerivWithinAt⟩
    exact (contDiffOn_const.smulRight (ih (h+1) k)).add
      (contDiffOn_const.smulRight (ih h (k+1)))

lemma hasDerivAt_sumJet_x {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => sumJet f h k (z,y)) (sumJet f (h+1) k (x,y)) x := by
  have H := (hasFDerivAt_sumJet hf hd h k (p := (x,y)) hy).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  simpa only [Function.comp_def,id_eq,gradient_apply,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero] using H

lemma hasDerivAt_sumJet_y {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => sumJet f h k (x,z)) (sumJet f h (k+1) (x,y)) y := by
  have H := (hasFDerivAt_sumJet hf hd h k (p := (x,y)) hy).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simpa only [Function.comp_def,id_eq,gradient_apply,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,zero_add] using H

/-- Arbitrarily many horizontal derivatives of every mixed series. -/
theorem iteratedDeriv_sumJet_x {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (m h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv m (fun z => sumJet f h k (z,y)) x = sumJet f (h+m) k (x,y) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (fun z => sumJet f h k (z,y)) =
        (fun z => sumJet f (h+m) k (z,y)) := funext ih
    rw [he]
    simpa only [Nat.add_assoc] using (hasDerivAt_sumJet_x hf hd (h+m) k x hy).deriv

/-- Arbitrarily many vertical derivatives of every mixed series, locally on y>0. -/
theorem iteratedDeriv_sumJet_y {f : ι → ℕ → ℕ → Plane → ℂ} (hf : HasSummableBandBounds f)
    (hd : HasMixedDerivatives f) (m h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv m (fun z => sumJet f h k (x,z)) y = sumJet f h (k+m) (x,y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (fun z => sumJet f h k (x,z)) =ᶠ[𝓝 y]
        (fun z => sumJet f h (k+m) (x,z)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using ih hz
    rw [he.deriv_eq]
    simpa only [Nat.add_assoc] using (hasDerivAt_sumJet_y hf hd h (k+m) x hy).deriv

/-- A single genuine mixed-jet sequence has the expected iterated horizontal derivatives. -/
theorem iteratedDeriv_sequence_x (f : ℕ → ℕ → Plane → ℂ)
    (hd : ∀ h k p, p∈upper → HasFDerivAt (f h k) (gradient (f (h+1) k p) (f h (k+1) p)) p)
    (m h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv m (fun z => f h k (z,y)) x = f (h+m) k (x,y) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    rw [show iteratedDeriv m (fun z => f h k (z,y)) = (fun z => f (h+m) k (z,y)) from funext ih]
    have H := (hd (h+m) k (x,y) hy).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    simpa only [Function.comp_def,id_eq,gradient_apply,Complex.ofReal_one,Complex.ofReal_zero,
      one_mul,zero_mul,add_zero,Nat.add_assoc] using H.deriv

/-- A single genuine mixed-jet sequence has the expected iterated vertical derivatives. -/
theorem iteratedDeriv_sequence_y (f : ℕ → ℕ → Plane → ℂ)
    (hd : ∀ h k p, p∈upper → HasFDerivAt (f h k) (gradient (f (h+1) k p) (f h (k+1) p)) p)
    (m h k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv m (fun z => f h k (x,z)) y = f h (k+m) (x,y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (fun z => f h k (x,z)) =ᶠ[𝓝 y] (fun z => f h (k+m) (x,z)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using ih hz
    rw [he.deriv_eq]
    have H := (hd h (k+m) (x,y) hy).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    simpa only [Function.comp_def,id_eq,gradient_apply,Complex.ofReal_one,Complex.ofReal_zero,
      one_mul,zero_mul,zero_add,Nat.add_assoc] using H.deriv

end DirichletWeylBound.PlaneJetSeries
