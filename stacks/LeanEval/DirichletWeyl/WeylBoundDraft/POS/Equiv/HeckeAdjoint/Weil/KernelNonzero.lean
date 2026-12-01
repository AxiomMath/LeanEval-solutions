module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeTau
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Tannery
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

set_option maxSynthPendingDepth 3

/-!
# Nonvanishing of the projected theta kernel

The affine coordinate `residueIndex N` of the projected kernels is the (unprojected) coset sum over the points
`(1 + 2N w₀, w₁, 4N w₂)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv.Weil.KernelNonzero
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaAffineIndex TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularDual

/-- The points of the affine coset. -/
def pt (N : ℕ) (w : Fin 3 → ℤ) : Fin 3 → ℝ := ![1 + 2 * (N:ℝ) * (w 0:ℝ), (w 1:ℝ), 4 * (N:ℝ) * (w 2:ℝ)]

lemma point_eq_pt (N : ℕ) [NeZero N] :
    ∃ u : Fin 3 → ℤ, ∀ w, point (width N) (period N) (residueIndex N) w = pt N (w + u) := by
  have hres : residue (width N) (period N) (representative (width N) (period N) (residueIndex N)) =
      residue (width N) (period N) ![4*(N:ℤ),0,0] := by
    rw [residue_representative, TernaryThetaAffineSourceAction.affine_index_residue]
  obtain ⟨u, hu⟩ := residue_eq_exists_shift _ _ _ _ hres
  have hpt : ∀ w, point (width N) (period N) (residueIndex N) w = pt N (w + u) := by
    intro w
    have h2 : representative (width N) (period N) (residueIndex N) + scale (width N) (period N) w
        = ![4*(N:ℤ),0,0] + scale (width N) (period N) (u + w) := by
      rw [hu, map_add]; abel
    unfold point
    rw [h2, realParameter_formula]
    funext i
    have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    fin_cases i
    · simp [pt, scale, width, period]
      field_simp
      ring
    · simp [pt, scale, width, period]
      field_simp
      ring
    · simp [pt, scale, width, period]
      left
      ring
  exact ⟨u, hpt⟩

lemma tsum_point (N : ℕ) [NeZero N] (F : (Fin 3 → ℝ) → ℂ) :
    ∑' w, F (point (width N) (period N) (residueIndex N) w) = ∑' w, F (pt N w) := by
  obtain ⟨u, hu⟩ := point_eq_pt N
  simp_rw [hu]
  exact (Equiv.addRight u).tsum_eq (fun w => F (pt N w))

lemma summable_point (N : ℕ) [NeZero N] (F : (Fin 3 → ℝ) → ℂ)
    (h : Summable fun w => F (point (width N) (period N) (residueIndex N) w)) :
    Summable fun w => F (pt N w) := by
  obtain ⟨u, hu⟩ := point_eq_pt N
  simp_rw [hu] at h
  exact (Equiv.addRight u).summable_iff.mp h

open TernaryThetaMajorant TernaryThetaPartialDerivatives in
lemma gaussian_pure_imag (z τ : ℍ) (hτ : τ.re = 0) (p : Fin 3 → ℝ) :
    TernaryThetaSchwartz.gaussian z τ p = ((Real.exp (-(2 * Real.pi * τ.im) * majorant z p) : ℝ) : ℂ) := by
  rw [TernaryThetaSchwartz.gaussian_apply, scalarTerm, vFactor, hτ]
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma even_ne_zero (N : ℕ) [NeZero N] (z τ : ℍ) (hτ : τ.re = 0) :
    TernaryThetaRectangularEvenKernel.normalized (width N) (period N) (residueIndex N) z τ ≠ 0 := by
  have hs := summable_point N (fun p => TernaryThetaSchwartz.gaussian z τ p)
    (TernaryThetaRectangularEvenKernel.summable (width N) (period N) (residueIndex N) z τ)
  simp_rw [gaussian_pure_imag z τ hτ] at hs
  have hs' := Complex.summable_ofReal.mp hs
  have hpos : 0 < ∑' w, Real.exp (-(2 * Real.pi * τ.im) * TernaryThetaMajorant.majorant z (pt N w)) :=
    hs'.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  unfold TernaryThetaRectangularEvenKernel.normalized TernaryThetaRectangularEvenKernel.raw
  have := tsum_point N (fun p => TernaryThetaSchwartz.gaussian z τ p)
  change (Real.sqrt τ.im : ℂ) * ∑' w, TernaryThetaSchwartz.gaussian z τ (point (width N) (period N) (residueIndex N) w) ≠ 0
  rw [this]
  simp_rw [gaussian_pure_imag z τ hτ]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul]
  exact_mod_cast (mul_pos (Real.sqrt_pos.mpr τ.im_pos) hpos).ne'

/-- The source point `1/8 + i` (for the odd asymptotics). -/
def zq : ℍ := ⟨(1/8 : ℂ) + Complex.I, by simp⟩

@[simp] lemma zq_re : zq.re = 1/8 := by simp [zq, UpperHalfPlane.re]
@[simp] lemma zq_im : zq.im = 1 := by simp [zq, UpperHalfPlane.im]

/-- Purely imaginary points. -/
def tauI (t : ℝ) (ht : 0 < t) : ℍ := ⟨(t : ℂ) * Complex.I, by simpa using ht⟩

@[simp] lemma tauI_re (t : ℝ) (ht : 0 < t) : (tauI t ht).re = 0 := by simp [tauI, UpperHalfPlane.re]
@[simp] lemma tauI_im (t : ℝ) (ht : 0 < t) : (tauI t ht).im = t := by simp [tauI, UpperHalfPlane.im]

/-- Majorant at `zq`. -/
lemma majorant_zq (p : Fin 3 → ℝ) :
    TernaryThetaMajorant.majorant zq p = (p 0 - p 2 / 8)^2 + (p 1 + p 0 / 4 - p 2 / 64)^2 / 2 + p 2 ^ 2 / 2 := by
  rw [TernaryThetaCoordinates.majorant_coordinates]
  simp
  ring

lemma negative_zq (p : Fin 3 → ℝ) :
    TernaryThetaOddSchwartz.negative zq p = p 1 + p 0 / 4 - p 2 / 64 - p 2 := by
  rw [TernaryThetaOddSchwartz.negative_formula]
  simp
  ring

lemma test_zq (t : ℝ) (ht : 0 < t) (p : Fin 3 → ℝ) :
    TernaryThetaOddSchwartz.test zq (tauI t ht) p =
      ((TernaryThetaOddSchwartz.negative zq p * Real.exp (-(2 * Real.pi * t) * TernaryThetaMajorant.majorant zq p) : ℝ) : ℂ) := by
  rw [TernaryThetaOddSchwartz.test_apply, TernaryThetaPartialDerivatives.scalarTerm,
    TernaryThetaPartialDerivatives.vFactor]
  simp only [tauI_re, tauI_im, Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- The base value of the majorant. -/
lemma majorant_lt {N : ℕ} (hN : 2 ≤ N) (w : Fin 3 → ℤ) (hw : w ≠ 0) :
    1 + 1 / 32 < TernaryThetaMajorant.majorant zq (pt N w) := by
  rw [majorant_zq]
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  by_cases h2 : w 2 = 0
  · by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h1; apply hw; funext i; fin_cases i <;> simp [h0, h1, h2]
      simp only [h2, h0, Int.cast_zero]
      rcases lt_or_gt_of_ne h1 with h | h
      · have : (w 1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : w 1 ≤ -1)
        nlinarith
      · have : (1:ℝ) ≤ w 1 := by exact_mod_cast (by omega : 1 ≤ w 1)
        nlinarith
    · have : (3:ℝ) ≤ |1 + 2 * N * (w 0 : ℝ)| := by
        rcases lt_or_gt_of_ne h0 with h | h
        · have : (w 0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : w 0 ≤ -1)
          rw [abs_of_nonpos (by nlinarith)]; nlinarith
        · have : (1:ℝ) ≤ w 0 := by exact_mod_cast (by omega : 1 ≤ w 0)
          rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have h9 : (9:ℝ) ≤ (1 + 2 * N * (w 0 : ℝ))^2 := by
        rw [← sq_abs]; nlinarith
      simp only [h2, Int.cast_zero]
      nlinarith [sq_nonneg (w 1 + (1 + 2 * N * (w 0 : ℝ)) / 4)]
  · have : (1:ℝ) ≤ |(w 2 : ℝ)| := by
      have : 1 ≤ |w 2| := Int.one_le_abs h2
      exact_mod_cast this
    have h1 : (1:ℝ) ≤ (w 2 : ℝ)^2 := by rw [← sq_abs]; nlinarith
    have h3 : (4:ℝ) ≤ (N:ℝ)^2 * (w 2 : ℝ)^2 := by nlinarith
    have h4 : (4 * (N:ℝ) * (w 2))^2 = 16 * ((N:ℝ)^2 * (w 2 : ℝ)^2) := by ring
    nlinarith [sq_nonneg (1 + 2 * (N:ℝ) * (w 0) - 4 * N * (w 2) / 8),
      sq_nonneg ((w 1 : ℝ) + (1 + 2 * N * (w 0 : ℝ)) / 4 - 4 * N * (w 2) / 64)]

open Filter Topology in
lemma odd_exists_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ∃ (t : ℝ) (ht : 0 < t),
      TernaryThetaRectangularVectorKernel.raw (width N) (period N) (residueIndex N) zq (tauI t ht) ≠ 0 := by
  set Q : (Fin 3 → ℝ) → ℝ := fun p => TernaryThetaMajorant.majorant zq p with hQ
  set n : (Fin 3 → ℝ) → ℝ := fun p => TernaryThetaOddSchwartz.negative zq p with hn
  have h0 : pt N 0 = ![1, 0, 0] := by
    funext i; fin_cases i <;> simp [pt]
  have hQ0 : Q (pt N 0) = 1 + 1/32 := by
    simp only [hQ, majorant_zq, h0]; norm_num [Matrix.cons_val_two]
  have hn0 : n (pt N 0) = 1/4 := by
    simp only [hn, negative_zq, h0]; norm_num [Matrix.cons_val_two]
  have hge : ∀ w, 1 + 1/32 ≤ Q (pt N w) := by
    intro w
    by_cases hw : w = 0
    · subst hw; rw [hQ0]
    · exact (majorant_lt hN w hw).le
  -- summability at `t = 1`
  have hs := summable_point N (fun p => TernaryThetaOddSchwartz.test zq (tauI 1 one_pos) p)
    (TernaryThetaRectangularVectorKernel.summable (width N) (period N) (residueIndex N) zq (tauI 1 one_pos))
  simp_rw [test_zq] at hs
  have hs1 := Complex.summable_ofReal.mp hs
  let f : ℝ → (Fin 3 → ℤ) → ℝ := fun t w => n (pt N w) * Real.exp (-(2 * Real.pi * t) * (Q (pt N w) - (1 + 1/32)))
  have hf1 : Summable (fun w => ‖f 1 w‖) := by
    have : Summable (fun w => Real.exp (2 * Real.pi * (1 + 1/32)) *
        (n (pt N w) * Real.exp (-(2 * Real.pi * 1) * Q (pt N w)))) := hs1.mul_left _
    refine (summable_norm_iff.mpr (this.congr fun w => ?_))
    simp only [f]
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hlim : Tendsto (fun t => ∑' w, f t w) atTop (𝓝 (1/4)) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f)
      (g := fun w => if w = 0 then (1/4 : ℝ) else 0) (bound := fun w => ‖f 1 w‖) hf1 ?_ ?_
    · rwa [tsum_ite_eq] at this
    · intro w
      by_cases hw : w = 0
      · subst hw
        simp only [f, hQ0, hn0]
        simpa using tendsto_const_nhds
      · simp only [hw, if_false, f]
        have hpos : 0 < Q (pt N w) - (1 + 1/32) := sub_pos.mpr (majorant_lt hN w hw)
        have : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t) * (Q (pt N w) - (1 + 1/32)))) atTop (𝓝 0) := by
          apply Real.tendsto_exp_atBot.comp
          have h1 : Tendsto (fun t : ℝ => t * (2 * Real.pi * (Q (pt N w) - (1 + 1/32)))) atTop atTop :=
            tendsto_id.atTop_mul_const (by positivity)
          refine (tendsto_neg_atTop_atBot.comp h1).congr fun t => ?_
          simp only [Function.comp]; ring
        simpa using this.const_mul (n (pt N w))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht w
      simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have := hge w
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) Real.pi_pos.le) (sub_nonneg.2 this)]
  obtain ⟨t, ht1, ht2⟩ := ((hlim.eventually_ne (by norm_num : (1/4:ℝ) ≠ 0)).and (eventually_gt_atTop (0:ℝ))).exists
  refine ⟨t, ht2, ?_⟩
  unfold TernaryThetaRectangularVectorKernel.raw
  have key := tsum_point N (fun p => TernaryThetaOddSchwartz.test zq (tauI t ht2) p)
  change ∑' w, TernaryThetaOddSchwartz.test zq (tauI t ht2) (point (width N) (period N) (residueIndex N) w) ≠ 0
  rw [key]
  simp_rw [test_zq]
  rw [← Complex.ofReal_tsum]
  have hfac : ∀ w, n (pt N w) * Real.exp (-(2 * Real.pi * t) * Q (pt N w)) =
      Real.exp (-(2 * Real.pi * t) * (1 + 1/32)) * f t w := by
    intro w
    simp only [f]
    have : Real.exp (-(2 * Real.pi * t) * Q (pt N w)) = Real.exp (-(2 * Real.pi * t) * (1 + 1/32)) *
        Real.exp (-(2 * Real.pi * t) * (Q (pt N w) - (1 + 1/32))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have : ∑' w, n (pt N w) * Real.exp (-(2 * Real.pi * t) * Q (pt N w)) =
      Real.exp (-(2 * Real.pi * t) * (1 + 1/32)) * ∑' w, f t w := by
    rw [← tsum_mul_left]; exact tsum_congr hfac
  simp only [hn, hQ] at this
  rw [this]
  exact_mod_cast mul_ne_zero (Real.exp_pos _).ne' ht1

/-- The projected theta kernel (at source `z`) satisfies the Weil law of parity `b`. -/
lemma isWeil_projKernel (N : ℕ) [NeZero N] (b : Bool) (z : ℍ) :
    IsWeil N b (fun s τ => if b then TernaryThetaAffineProjectedKernels.odd N s z τ
      else TernaryThetaAffineProjectedKernels.even N s z τ) := by
  cases b
  · exact ⟨fun τ r => TernaryThetaAffineProjectedKernels.even_T N r z τ,
      fun τ r => TernaryThetaAffineProjectedKernels.even_S N r z τ,
      fun τ => TernaryThetaAffineProjectedKernels.even_mem_fixed N z τ⟩
  · exact ⟨fun τ r => TernaryThetaAffineProjectedKernels.odd_T N r z τ,
      fun τ r => TernaryThetaAffineProjectedKernels.odd_S N r z τ,
      fun τ => TernaryThetaAffineProjectedKernels.odd_mem_fixed N z τ⟩

/-- A nonzero Weil vector function of even parity, for every level `N`. -/
theorem exists_isWeil_ne_zero_even (N : ℕ) [NeZero N] :
    ∃ A : VecFun N, IsWeil N false A ∧ ∃ τ : ℍ, (fun s => A s τ) ≠ 0 := by
  refine ⟨_, isWeil_projKernel N false UpperHalfPlane.I, UpperHalfPlane.I, fun h => ?_⟩
  have := congrFun h (residueIndex N)
  simp only [Bool.false_eq_true, if_false, Pi.zero_apply] at this
  unfold TernaryThetaAffineProjectedKernels.even at this
  rw [TernaryThetaAffineSourceSpace.project_affine] at this
  exact even_ne_zero N _ _ (by simp [UpperHalfPlane.re]) this

/-- A nonzero Weil vector function of odd parity, for every level `N ≥ 2`. -/
theorem exists_isWeil_ne_zero_odd (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ∃ A : VecFun N, IsWeil N true A ∧ ∃ τ : ℍ, (fun s => A s τ) ≠ 0 := by
  obtain ⟨t, ht, hne⟩ := odd_exists_ne_zero hN
  let z : ℍ := ⟨2 * (zq : ℂ), by simpa using zq.im_pos⟩
  have hz : TernaryThetaSelectedDilation.halfSource z = zq := by
    apply UpperHalfPlane.ext; simp [TernaryThetaSelectedDilation.halfSource, z]
  refine ⟨_, isWeil_projKernel N true z, tauI t ht, fun h => ?_⟩
  have := congrFun h (residueIndex N)
  simp only [if_true, Pi.zero_apply] at this
  unfold TernaryThetaAffineProjectedKernels.odd at this
  rw [TernaryThetaAffineSourceSpace.project_affine, hz] at this
  unfold TernaryThetaRectangularVectorKernel.normalized at this
  rcases mul_eq_zero.mp this with h1 | h1
  · have : 0 < (tauI t ht).im ^ (3/2 : ℝ) := Real.rpow_pos_of_pos (by simpa using ht) _
    exact this.ne' (by exact_mod_cast h1)
  · exact hne h1

/-! ### Level `N = 1`, odd parity -/
section LevelOne
open CongruenceSubgroup TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction TernaryThetaAffineSourceSpace
open scoped MatrixGroups

/-- The six residue classes (mod `(8,4,4)`) of the `Γ₀(1)`-orbit of `(0,0,1)`, a non-self-negative orbit. -/
def OList : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 3, 0), (2, 3, 1), (4, 0, 1), (4, 3, 0), (6, 3, 1)]

/-- The residue of `v` lies in the `Γ₀(1)`-orbit of `(0,0,1)`. -/
def InO (v : Fin 3 → ℤ) : Prop := (v 0 % 8, v 1 % 4, v 2 % 4) ∈ OList

open Classical in
instance : DecidablePred InO := fun _ => Classical.propDecidable _

lemma OList_T : ∀ x y z : ℤ, 0 ≤ x → x < 8 → 0 ≤ y → y < 4 → 0 ≤ z → z < 4 →
    (((x + 2 * z) % 8, (y - x - z) % 4, z % 4) ∈ OList ↔ (x, y, z) ∈ OList) := by
  intro x y z hx0 hx1 hy0 hy1 hz0 hz1
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

lemma OList_S : ∀ x y z : ℤ, 0 ≤ x → x < 8 → 0 ≤ y → y < 4 → 0 ≤ z → z < 4 →
    (((-x) % 8, (-z) % 4, (-y) % 4) ∈ OList ↔ (x, y, z) ∈ OList) := by
  intro x y z hx0 hx1 hy0 hy1 hz0 hz1
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

lemma residue_eq_iff (A N : ℕ) (v u : Fin 3 → ℤ) :
    residue A N v = residue A N u ↔
      v 0 % ((2 * A ^ 2 : ℕ) : ℤ) = u 0 % ((2 * A ^ 2 : ℕ) : ℤ) ∧
      v 1 % (N : ℤ) = u 1 % (N : ℤ) ∧ v 2 % (N : ℤ) = u 2 % (N : ℤ) := by
  simp only [residue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
  rw [ZMod.intCast_eq_intCast_iff', ZMod.intCast_eq_intCast_iff', ZMod.intCast_eq_intCast_iff']

lemma residue_one_eq_iff (v u : Fin 3 → ℤ) :
    residue (width 1) (period 1) v = residue (width 1) (period 1) u ↔
      v 0 % 8 = u 0 % 8 ∧ v 1 % 4 = u 1 % 4 ∧ v 2 % 4 = u 2 % 4 := by
  rw [residue_eq_iff]
  have h1 : ((2 * width 1 ^ 2 : ℕ) : ℤ) = 8 := by simp [width]
  have h2 : ((period 1 : ℕ) : ℤ) = 4 := by simp [period]
  rw [h1, h2]

lemma InO_congr {v u : Fin 3 → ℤ}
    (h : residue (width 1) (period 1) v = residue (width 1) (period 1) u) : InO v ↔ InO u := by
  rw [residue_one_eq_iff] at h
  unfold InO
  rw [h.1, h.2.1, h.2.2]

lemma action_one_formula (g : Gamma0 1) (v : Fin 3 → ℤ) :
    action g v = ![(g.val 0 0 * g.val 1 1 + g.val 0 1 * g.val 1 0) * v 0 +
      2 * g.val 0 1 * g.val 1 1 * v 2 - 2 * g.val 0 0 * g.val 1 0 * v 1,
      g.val 0 0 ^ 2 * v 1 - g.val 0 0 * g.val 0 1 * v 0 - g.val 0 1 ^ 2 * v 2,
      g.val 1 1 ^ 2 * v 2 + g.val 1 0 * g.val 1 1 * v 0 - g.val 1 0 ^ 2 * v 1] := by
  have h := TernaryThetaAffineSourceLattice.lower_mul g
  simp only [Nat.cast_one, one_mul] at h
  simp [action, h]

/-- Membership of an `SL(2,ℤ)` matrix in `Γ₀(1)`. -/
def mk1 (σ : SL(2, ℤ)) : Gamma0 1 := ⟨σ, Gamma0_mem.mpr (Subsingleton.elim _ _)⟩

lemma action_S (v : Fin 3 → ℤ) : action (mk1 ModularGroup.S) v = ![-v 0, -v 2, -v 1] := by
  rw [action_one_formula]
  funext i
  fin_cases i <;> simp [mk1, ModularGroup.S]

lemma action_T (v : Fin 3 → ℤ) : action (mk1 ModularGroup.T) v = ![v 0 + 2 * v 2, v 1 - v 0 - v 2, v 2] := by
  rw [action_one_formula]
  funext i
  fin_cases i <;> simp [mk1, ModularGroup.T]

lemma InO_action_S (v : Fin 3 → ℤ) : InO (action (mk1 ModularGroup.S) v) ↔ InO v := by
  rw [action_S]
  have := OList_S (v 0 % 8) (v 1 % 4) (v 2 % 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold InO
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← this]
  have e0 : (-v 0) % 8 = (-(v 0 % 8)) % 8 := by omega
  have e1 : (-v 2) % 4 = (-(v 2 % 4)) % 4 := by omega
  have e2 : (-v 1) % 4 = (-(v 1 % 4)) % 4 := by omega
  rw [e0, e1, e2]

lemma InO_action_T (v : Fin 3 → ℤ) : InO (action (mk1 ModularGroup.T) v) ↔ InO v := by
  rw [action_T]
  have := OList_T (v 0 % 8) (v 1 % 4) (v 2 % 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Int.emod_emod_of_dvd _ (by norm_num : (4:ℤ) ∣ 4)] at this
  unfold InO
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← this]
  have e0 : (v 0 + 2 * v 2) % 8 = ((v 0 % 8) + 2 * (v 2 % 4)) % 8 := by omega
  have e1 : (v 1 - v 0 - v 2) % 4 = ((v 1 % 4) - (v 0 % 8) - (v 2 % 4)) % 4 := by omega
  rw [e0, e1]

/-- `InO` is invariant under the whole group `Γ₀(1) = SL(2,ℤ)`. -/
lemma InO_action (g : Gamma0 1) (v : Fin 3 → ℤ) : InO (action g v) ↔ InO v := by
  have hg : g = mk1 g.val := rfl
  have key : ∀ σ : SL(2, ℤ), σ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} →
      ∀ v, InO (action (mk1 σ) v) ↔ InO v := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact InO_action_S
      · exact InO_action_T
    | one => intro v; rw [show mk1 1 = 1 from rfl, action_one]
    | mul x y _ _ hx hy =>
      intro v
      rw [show mk1 (x * y) = mk1 x * mk1 y from rfl, action_mul, hx, hy]
    | inv x _ hx =>
      intro v
      rw [← hx (action (mk1 x⁻¹) v), show mk1 x⁻¹ = (mk1 x)⁻¹ from rfl]
      have : action (mk1 x) (action (mk1 x)⁻¹ v) = v := by
        rw [← action_mul, mul_inv_cancel, action_one]
      rw [this]
  rw [hg]
  exact key _ (by simp [SpecialLinearGroup.SL2Z_generators]) v

open Filter Topology in
/-- Dominated-convergence asymptotics `∑ n_i e^{-2πt(Q_i-Q₀)} → ∑_{Q_i = Q₀} n_i` as `t → ∞`. -/
lemma tendsto_tsum_exp {ι : Type*} (n Q : ι → ℝ) (Q0 : ℝ) (hge : ∀ i, Q0 ≤ Q i)
    (hs : Summable fun i => n i * Real.exp (-(2 * Real.pi * 1) * Q i)) :
    Tendsto (fun t : ℝ => ∑' i, n i * Real.exp (-(2 * Real.pi * t) * (Q i - Q0))) atTop
      (𝓝 (∑' i, if Q i = Q0 then n i else 0)) := by
  let f : ℝ → ι → ℝ := fun t i => n i * Real.exp (-(2 * Real.pi * t) * (Q i - Q0))
  have hf1 : Summable (fun i => ‖f 1 i‖) := by
    have : Summable (fun i => Real.exp (2 * Real.pi * Q0) *
        (n i * Real.exp (-(2 * Real.pi * 1) * Q i))) := hs.mul_left _
    refine summable_norm_iff.mpr (this.congr fun i => ?_)
    simp only [f]
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2; ring
  refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f)
    (g := fun i => if Q i = Q0 then n i else 0) (bound := fun i => ‖f 1 i‖) hf1 ?_ ?_
  · intro i
    by_cases hi : Q i = Q0
    · simp only [f, hi, if_true, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [hi, if_false, f]
      have hpos : 0 < Q i - Q0 := sub_pos.mpr (lt_of_le_of_ne (hge i) (Ne.symm hi))
      have : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t) * (Q i - Q0))) atTop (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        have h1 : Tendsto (fun t : ℝ => t * (2 * Real.pi * (Q i - Q0))) atTop atTop :=
          tendsto_id.atTop_mul_const (by positivity)
        refine (tendsto_neg_atTop_atBot.comp h1).congr fun t => ?_
        simp only [Function.comp]; ring
      simpa using this.const_mul (n i)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht i
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have := hge i
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) Real.pi_pos.le) (sub_nonneg.2 this)]

/-- The base point `(0,-1,0)`. -/
def vstar : Fin 3 → ℤ := ![0, -1, 0]

/-- The majorant of the (dual) lattice vector `v` at the source `zq`. -/
def Qv (v : Fin 3 → ℤ) : ℝ := TernaryThetaMajorant.majorant zq (realParameter (width 1) (period 1) v)

/-- The odd linear form of the (dual) lattice vector `v` at the source `zq`. -/
def nv (v : Fin 3 → ℤ) : ℝ := TernaryThetaOddSchwartz.negative zq (realParameter (width 1) (period 1) v)

lemma realParameter_one (v : Fin 3 → ℤ) :
    realParameter (width 1) (period 1) v = ![(v 0 : ℝ) / 4, (v 1 : ℝ) / 4, (v 2 : ℝ)] := by
  rw [realParameter_formula]
  simp [width, period]
  norm_num

lemma Qv_formula (v : Fin 3 → ℤ) :
    Qv v = ((v 0 : ℝ) / 4 - v 2 / 8) ^ 2 + ((v 1 : ℝ) / 4 + (v 0 : ℝ) / 16 - v 2 / 64) ^ 2 / 2 +
      (v 2 : ℝ) ^ 2 / 2 := by
  unfold Qv
  rw [majorant_zq, realParameter_one]
  simp
  ring

lemma nv_formula (v : Fin 3 → ℤ) :
    nv v = (v 1 : ℝ) / 4 + (v 0 : ℝ) / 16 - v 2 / 64 - v 2 := by
  unfold nv
  rw [negative_zq, realParameter_one]
  simp
  ring

lemma Qv_vstar : Qv vstar = 1 / 32 := by
  rw [Qv_formula]; norm_num [vstar, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

lemma nv_vstar : nv vstar = -1 / 4 := by
  rw [nv_formula]; norm_num [vstar, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

lemma InO_vstar : InO vstar := by
  simp [InO, OList, vstar]

lemma Qv_lower {v : Fin 3 → ℤ} (hv : InO v) : 1 / 32 < Qv v ∨ v = vstar := by
  rw [Qv_formula]
  simp only [InO, OList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
  by_cases h2 : v 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, v 0 = 4 * m := ⟨v 0 / 4, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, v 1 = 4 * k - 1 := ⟨v 1 / 4 + 1, by omega⟩
    have hm' : (v 0 : ℝ) = 4 * m := by exact_mod_cast hm
    have hk' : (v 1 : ℝ) = 4 * k - 1 := by exact_mod_cast hk
    rw [h2, hm', hk']
    simp only [Int.cast_zero]
    by_cases hm0 : m = 0
    · by_cases hk0 : k = 0
      · right
        funext i; fin_cases i <;> simp [vstar, hm, hk, hk0, hm0, h2]
      · left
        subst hm0
        have : (3:ℝ)/4 ≤ |(k:ℝ) - 1/4| := by
          rcases lt_or_gt_of_ne hk0 with h | h
          · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
            rw [abs_of_neg (by linarith)]; linarith
          · have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
            rw [abs_of_pos (by linarith)]; linarith
        have h9 : (9:ℝ)/16 ≤ ((k:ℝ) - 1/4) ^ 2 := by rw [← sq_abs]; nlinarith
        push_cast
        nlinarith [h9]
    · left
      have : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h1 : (1:ℝ) ≤ (m:ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg ((4 * (k:ℝ) - 1) / 4 + 4 * m / 16), sq_nonneg ((m:ℝ) - 0)]
  · left
    have : (1:ℝ) ≤ |(v 2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    have h1 : (1:ℝ) ≤ (v 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg ((v 0 : ℝ) / 4 - v 2 / 8), sq_nonneg ((v 1 : ℝ) / 4 + (v 0 : ℝ) / 16 - v 2 / 64)]

/-- The lattice vector `rep r + scale w` of the coset `r`. -/
def vec (r : Residues (width 1) (period 1)) (w : Fin 3 → ℤ) : Fin 3 → ℤ :=
  representative (width 1) (period 1) r + scale (width 1) (period 1) w

lemma residue_vec (r : Residues (width 1) (period 1)) (w : Fin 3 → ℤ) :
    residue (width 1) (period 1) (vec r w) = r := by
  unfold vec
  rw [map_add, residue_representative,
    (residue_zero_iff (width 1) (period 1) _).mpr ⟨w, rfl⟩, add_zero]

lemma scale_injective : Function.Injective (scale (width 1) (period 1)) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, width, period] at h0 h1 h2
  funext i
  fin_cases i
  · simp only [Fin.zero_eta]; omega
  · simp only [Fin.mk_one]; omega
  · show v 2 = w 2; omega

lemma vec_injective (r : Residues (width 1) (period 1)) : Function.Injective (vec r) := by
  intro w w' h
  exact scale_injective (add_left_cancel h)

/-- The weights of the orbit sum. -/
def Dfun : Residues (width 1) (period 1) → ℂ :=
  fun r => if InO (representative (width 1) (period 1) r) then 1 else 0

lemma Dfun_residue (v : Fin 3 → ℤ) :
    Dfun (residue (width 1) (period 1) v) = if InO v then 1 else 0 := by
  unfold Dfun
  have := InO_congr (residue_representative (width 1) (period 1) (residue (width 1) (period 1) v))
  simp only [this]

lemma Dfun_mem_fixed : Dfun ∈ fixed 1 := by
  rw [mem_fixed]
  intro g r
  obtain ⟨v, rfl⟩ := residue_surjective (width 1) (period 1) r
  rw [act_residue, Dfun_residue, Dfun_residue]
  simp only [InO_action]

lemma InO_vec {r : Residues (width 1) (period 1)} (hr : InO (representative (width 1) (period 1) r))
    (w : Fin 3 → ℤ) : InO (vec r w) :=
  (InO_congr (by rw [residue_vec, residue_representative])).mpr hr

/-- The residue class of the minimal vector. -/
def rstar : Residues (width 1) (period 1) := residue (width 1) (period 1) vstar

/-- `F r t = e^{2π t / 32} ∑_w n e^{-2π t Q}`. -/
def Fsum (r : Residues (width 1) (period 1)) (t : ℝ) : ℝ :=
  ∑' w, nv (vec r w) * Real.exp (-(2 * Real.pi * t) * (Qv (vec r w) - 1 / 32))

lemma term_eq (r : Residues (width 1) (period 1)) (t : ℝ) (ht : 0 < t) (w : Fin 3 → ℤ) :
    TernaryThetaRectangularVectorKernel.term (width 1) (period 1) r zq (tauI t ht) w =
      ((nv (vec r w) * Real.exp (-(2 * Real.pi * t) * Qv (vec r w)) : ℝ) : ℂ) := by
  have h1 : TernaryThetaRectangularVectorKernel.term (width 1) (period 1) r zq (tauI t ht) w =
      TernaryThetaOddSchwartz.test zq (tauI t ht) (realParameter (width 1) (period 1) (vec r w)) := rfl
  rw [h1, test_zq]
  rfl

lemma raw_eq (r : Residues (width 1) (period 1)) (t : ℝ) (ht : 0 < t) :
    TernaryThetaRectangularVectorKernel.raw (width 1) (period 1) r zq (tauI t ht) =
      ((Real.exp (-(2 * Real.pi * t) * (1 / 32)) * Fsum r t : ℝ) : ℂ) := by
  unfold TernaryThetaRectangularVectorKernel.raw Fsum
  have h : ∀ w, TernaryThetaRectangularVectorKernel.term (width 1) (period 1) r zq (tauI t ht) w =
      ((Real.exp (-(2 * Real.pi * t) * (1 / 32)) *
        (nv (vec r w) * Real.exp (-(2 * Real.pi * t) * (Qv (vec r w) - 1 / 32))) : ℝ) : ℂ) := by
    intro w
    rw [term_eq]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [tsum_congr h, ← Complex.ofReal_tsum, tsum_mul_left]

open Filter Topology in
lemma tendsto_Fsum {r : Residues (width 1) (period 1)}
    (hr : InO (representative (width 1) (period 1) r)) :
    Tendsto (fun t => Fsum r t) atTop (𝓝 (∑' w, if Qv (vec r w) = 1 / 32 then nv (vec r w) else 0)) := by
  have hge : ∀ w, 1 / 32 ≤ Qv (vec r w) := by
    intro w
    rcases Qv_lower (InO_vec hr w) with h | h
    · exact h.le
    · rw [h, Qv_vstar]
  have hs : Summable fun w => nv (vec r w) * Real.exp (-(2 * Real.pi * 1) * Qv (vec r w)) := by
    have : Summable fun w => TernaryThetaRectangularVectorKernel.term (width 1) (period 1) r zq (tauI 1 one_pos) w :=
      TernaryThetaRectangularVectorKernel.summable (width 1) (period 1) r zq (tauI 1 one_pos)
    simp_rw [term_eq] at this
    exact Complex.summable_ofReal.mp this
  exact tendsto_tsum_exp _ _ _ hge hs

lemma limit_coset {r : Residues (width 1) (period 1)}
    (hr : InO (representative (width 1) (period 1) r)) :
    (∑' w, if Qv (vec r w) = 1 / 32 then nv (vec r w) else 0) = if r = rstar then -1 / 4 else 0 := by
  have key : ∀ w, Qv (vec r w) = 1 / 32 → vec r w = vstar := by
    intro w hw
    rcases Qv_lower (InO_vec hr w) with h | h
    · rw [hw] at h; exact absurd h (lt_irrefl _)
    · exact h
  split_ifs with h
  · subst h
    obtain ⟨u, hu⟩ := residue_eq_exists_shift (width 1) (period 1) vstar
      (representative (width 1) (period 1) rstar) (by rw [residue_representative]; rfl)
    have hu' : vec rstar u = vstar := by rw [hu]; unfold vec; abel
    rw [tsum_eq_single u]
    · rw [if_pos (by rw [hu', Qv_vstar]), hu', nv_vstar]
    · intro w hw
      rw [if_neg]
      intro hQ
      exact hw (vec_injective _ ((key w hQ).trans hu'.symm))
  · have h0 : ∀ w, (if Qv (vec r w) = 1 / 32 then nv (vec r w) else 0) = 0 := by
      intro w
      rw [if_neg]
      intro hQ
      apply h
      have := congrArg (residue (width 1) (period 1)) (key w hQ)
      rw [residue_vec] at this
      exact this
    rw [tsum_congr h0, tsum_zero]

/-- The orbit sum of the rescaled kernel coefficients. -/
def Esum (t : ℝ) : ℝ :=
  ∑ r : Residues (width 1) (period 1), if InO (representative (width 1) (period 1) r) then Fsum r t else 0

lemma InO_rstar : InO (representative (width 1) (period 1) rstar) :=
  (InO_congr (by rw [residue_representative]; rfl)).mpr InO_vstar

open Filter Topology in
lemma tendsto_Esum : Tendsto Esum atTop (𝓝 (-1 / 4)) := by
  have : Tendsto Esum atTop (𝓝 (∑ r : Residues (width 1) (period 1),
      if InO (representative (width 1) (period 1) r) then
        (∑' w, if Qv (vec r w) = 1 / 32 then nv (vec r w) else 0) else 0)) := by
    refine tendsto_finset_sum _ fun r _ => ?_
    by_cases hr : InO (representative (width 1) (period 1) r)
    · simp only [hr, if_true]; exact tendsto_Fsum hr
    · simp only [hr, if_false]; exact tendsto_const_nhds
  convert this using 1
  symm
  rw [Finset.sum_eq_single rstar]
  · rw [if_pos InO_rstar, limit_coset InO_rstar, if_pos rfl]
  · intro r _ hne
    split_ifs with hr
    · rw [limit_coset hr, if_neg hne]
    · rfl
  · simp

lemma gram_Dfun (t : ℝ) (ht : 0 < t) :
    FinitePermutationProjector.gram (fun s => TernaryThetaRectangularVectorKernel.normalized (width 1) (period 1) s zq
      (tauI t ht)) Dfun =
      ((t ^ (3 / 2 : ℝ) * Real.exp (-(2 * Real.pi * t) * (1 / 32)) * Esum t : ℝ) : ℂ) := by
  unfold FinitePermutationProjector.gram Esum
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : InO (representative (width 1) (period 1) r)
  · simp [Dfun, hr, TernaryThetaRectangularVectorKernel.normalized, raw_eq]
    ring
  · simp [Dfun, hr]

/-- **Level `N = 1`, odd parity**: there is a nonzero odd Weil vector function.  The coset of `(1,0,0)` is
self-negative, so we use instead the `Γ₀(1)`-orbit of the residue `(0,0,1)` (six cosets, not self-negative);
the sum of the odd kernel over that orbit is `∼ -1/4 · e^{-2πt/32}` as `Im τ = t → ∞` (unique minimal point `(0,-1,0)`),
hence the orbit-projection of the kernel does not vanish. -/
theorem exists_isWeil_ne_zero_odd_one :
    ∃ A : VecFun 1, IsWeil 1 true A ∧ ∃ τ : ℍ, (fun s => A s τ) ≠ 0 := by
  obtain ⟨t, ht1, ht2⟩ := ((tendsto_Esum.eventually_ne (by norm_num : (-1 / 4 : ℝ) ≠ 0)).and
    (Filter.eventually_gt_atTop (0:ℝ))).exists
  let z : ℍ := ⟨2 * (zq : ℂ), by simpa using zq.im_pos⟩
  have hz : TernaryThetaSelectedDilation.halfSource z = zq := by
    apply UpperHalfPlane.ext; simp [TernaryThetaSelectedDilation.halfSource, z]
  refine ⟨_, isWeil_projKernel 1 true z, tauI t ht2, fun h => ?_⟩
  have hP : project 1 (fun s => TernaryThetaRectangularVectorKernel.normalized (width 1) (period 1) s zq
      (tauI t ht2)) = 0 := by
    funext s
    have := congrFun h s
    simp only [if_true, Pi.zero_apply] at this
    unfold TernaryThetaAffineProjectedKernels.odd at this
    rw [hz] at this
    exact this
  have hadj := project_self_adjoint 1 (fun s => TernaryThetaRectangularVectorKernel.normalized (width 1) (period 1) s zq
      (tauI t ht2)) Dfun
  have hD : project 1 Dfun = Dfun := FinitePermutationProjector.project_eq_self (image 1) Dfun_mem_fixed
  rw [hP, hD, gram_Dfun] at hadj
  simp only [FinitePermutationProjector.gram, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hadj
  have hpos : 0 < t ^ (3 / 2 : ℝ) * Real.exp (-(2 * Real.pi * t) * (1 / 32)) :=
    mul_pos (Real.rpow_pos_of_pos ht2 _) (Real.exp_pos _)
  have := (mul_ne_zero hpos.ne' ht1)
  exact this (by exact_mod_cast hadj.symm)

end LevelOne

end DirichletWeylBound.POS.Equiv.Weil.KernelNonzero
