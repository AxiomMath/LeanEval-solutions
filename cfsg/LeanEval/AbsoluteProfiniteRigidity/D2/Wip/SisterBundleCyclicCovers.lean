module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Tactic

@[expose] public section

/-!
# Cyclic covers of the sister of the figure-eight complement

The monodromy of the sister once-punctured-torus bundle is
`!![-3, 1; -1, 0]`.  This file records the elementary integral calculation
behind Lemma 7.4 of the source paper: the torsion lattice associated to its
`d`-fold cyclic cover has order strictly greater than five when `d ≥ 3`.
-/

namespace Submission.SisterBundleCyclicCovers

noncomputable section

/-- The action on the first homology of the punctured-torus fibre. -/
def sisterMonodromy : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-3, 1; -1, 0]

theorem sisterMonodromy_det : sisterMonodromy.det = 1 := by
  norm_num [sisterMonodromy, Matrix.det_fin_two]

mutual
  /-- Positive magnitudes of the traces: `2, 3, 7, 18, 47, ...`. -/
  def traceMagnitude : ℕ → ℕ
    | 0 => 2
    | n + 1 => traceMagnitude n + traceGap n

  /-- The positive successive gaps: `1, 4, 11, 29, ...`. -/
  def traceGap : ℕ → ℕ
    | 0 => 1
    | n + 1 => traceMagnitude n + 2 * traceGap n
end

@[simp] theorem traceMagnitude_zero : traceMagnitude 0 = 2 := rfl

@[simp] theorem traceMagnitude_succ (n : ℕ) :
    traceMagnitude (n + 1) = traceMagnitude n + traceGap n := rfl

@[simp] theorem traceGap_zero : traceGap 0 = 1 := rfl

@[simp] theorem traceGap_succ (n : ℕ) :
    traceGap (n + 1) = traceMagnitude n + 2 * traceGap n := rfl

theorem traceGap_pos (n : ℕ) : 0 < traceGap n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [traceGap_succ]
      omega

theorem traceMagnitude_lt_succ (n : ℕ) :
    traceMagnitude n < traceMagnitude (n + 1) := by
  rw [traceMagnitude_succ]
  exact Nat.lt_add_of_pos_right (traceGap_pos n)

theorem traceMagnitude_strictMono : StrictMono traceMagnitude :=
  strictMono_nat_of_lt_succ traceMagnitude_lt_succ

theorem traceMagnitude_recurrence (n : ℕ) :
    traceMagnitude (n + 2) + traceMagnitude n =
      3 * traceMagnitude (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 by omega]
  rw [traceMagnitude_succ, traceGap_succ, traceMagnitude_succ]
  omega

theorem sisterMonodromy_sq :
    sisterMonodromy ^ 2 = (-3 : ℤ) • sisterMonodromy - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sisterMonodromy, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

theorem sisterMonodromy_pow_recurrence (n : ℕ) :
    sisterMonodromy ^ (n + 2) =
      (-3 : ℤ) • sisterMonodromy ^ (n + 1) - sisterMonodromy ^ n := by
  calc
    sisterMonodromy ^ (n + 2) =
        sisterMonodromy ^ n * sisterMonodromy ^ 2 := by
      rw [pow_add]
    _ = sisterMonodromy ^ n * ((-3 : ℤ) • sisterMonodromy - 1) := by
      rw [sisterMonodromy_sq]
    _ = (-3 : ℤ) • sisterMonodromy ^ (n + 1) - sisterMonodromy ^ n := by
      rw [mul_sub, Matrix.mul_smul, mul_one, pow_succ]

theorem sisterMonodromy_trace_recurrence (n : ℕ) :
    (sisterMonodromy ^ (n + 2)).trace =
      -3 * (sisterMonodromy ^ (n + 1)).trace -
        (sisterMonodromy ^ n).trace := by
  rw [sisterMonodromy_pow_recurrence]
  rw [Matrix.trace_sub, Matrix.trace_smul]
  norm_num

/-- The trace has alternating sign and the positive magnitudes above. -/
theorem sisterMonodromy_trace (n : ℕ) :
    (sisterMonodromy ^ n).trace =
      (-1 : ℤ) ^ n * (traceMagnitude n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      norm_num [Matrix.trace_fin_two]
  | one =>
      norm_num [sisterMonodromy, Matrix.trace_fin_two]
  | more n hn hn1 =>
      rw [sisterMonodromy_trace_recurrence, hn1, hn]
      have hrec' :
          (traceMagnitude (n + 2) : ℤ) + traceMagnitude n =
            3 * traceMagnitude (n + 1) := by
        exact_mod_cast traceMagnitude_recurrence n
      have hrec : 3 * (traceMagnitude (n + 1) : ℤ) -
          traceMagnitude n = traceMagnitude (n + 2) := by
        omega
      calc
        -3 * ((-1 : ℤ) ^ (n + 1) * traceMagnitude (n + 1)) -
            (-1 : ℤ) ^ n * traceMagnitude n =
            (-1 : ℤ) ^ n *
              (3 * traceMagnitude (n + 1) - traceMagnitude n) := by
          rw [pow_succ]
          ring
        _ = (-1 : ℤ) ^ n * traceMagnitude (n + 2) := by rw [hrec]
        _ = (-1 : ℤ) ^ (n + 2) * traceMagnitude (n + 2) := by
          rw [pow_add]
          norm_num

theorem traceMagnitude_three : traceMagnitude 3 = 18 := by
  norm_num [traceMagnitude, traceGap]

theorem traceMagnitude_ge_eighteen {d : ℕ} (hd : 3 ≤ d) :
    18 ≤ traceMagnitude d := by
  rw [← traceMagnitude_three]
  exact traceMagnitude_strictMono.monotone hd

/-- The determinant of `A - I` for a two-by-two matrix. -/
theorem det_sub_one_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (A - 1).det = A.det - A.trace + 1 := by
  rw [Matrix.det_fin_two (A - 1), Matrix.det_fin_two A,
    Matrix.trace_fin_two A]
  simp only [Matrix.sub_apply, Matrix.one_apply]
  norm_num
  ring

theorem sisterMonodromy_pow_sub_one_det (d : ℕ) :
    (sisterMonodromy ^ d - 1).det =
      2 - (sisterMonodromy ^ d).trace := by
  rw [det_sub_one_fin_two, Matrix.det_pow, sisterMonodromy_det]
  norm_num
  ring

/-- The lattice torsion order in every cyclic cover of degree at least three
is strictly greater than five. -/
theorem sisterMonodromy_pow_sub_one_det_natAbs_gt_five
    {d : ℕ} (hd : 3 ≤ d) :
    5 < (sisterMonodromy ^ d - 1).det.natAbs := by
  rw [sisterMonodromy_pow_sub_one_det]
  have htrace :
      18 ≤ (sisterMonodromy ^ d).trace.natAbs := by
    rw [sisterMonodromy_trace]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    norm_num
    exact traceMagnitude_ge_eighteen hd
  have htriangle := Int.natAbs_add_le
    ((sisterMonodromy ^ d).trace - 2) 2
  have hrewrite :
      ((sisterMonodromy ^ d).trace - 2 + 2).natAbs =
        (sisterMonodromy ^ d).trace.natAbs := by ring_nf
  rw [hrewrite] at htriangle
  norm_num at htriangle
  have hneg :
      2 - (sisterMonodromy ^ d).trace =
        -((sisterMonodromy ^ d).trace - 2) := by ring
  rw [hneg, Int.natAbs_neg]
  omega

/-- The finite abelian torsion lattice associated to the `d`-fold cyclic
cover.  It is the cokernel of `φᵈ - I` on the fibre homology. -/
abbrev TorsionLattice (d : ℕ) :=
  (Fin 2 → ℤ) ⧸ (Matrix.toLin' (sisterMonodromy ^ d - 1)).range

theorem sisterMonodromy_pow_sub_one_det_ne_zero
    {d : ℕ} (hd : 3 ≤ d) :
    (sisterMonodromy ^ d - 1).det ≠ 0 := by
  intro hzero
  have h := sisterMonodromy_pow_sub_one_det_natAbs_gt_five hd
  simp [hzero] at h

theorem sisterMonodromy_pow_sub_one_toLin_injective
    {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (Matrix.toLin' (sisterMonodromy ^ d - 1)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
    LinearMap.det_toLin']
  exact sisterMonodromy_pow_sub_one_det_ne_zero hd

/-- For `d ≥ 3`, the full-rank image of `φᵈ - I` has finite lattice
quotient. -/
theorem torsionLattice_finite {d : ℕ} (hd : 3 ≤ d) :
    Finite (TorsionLattice d) := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLin' (sisterMonodromy ^ d - 1)
  apply Submodule.finiteQuotientOfFreeOfRankEq f.range
  exact LinearMap.finrank_range_of_inj
    (sisterMonodromy_pow_sub_one_toLin_injective hd)

/-- The cokernel has exactly the determinant order predicted by the usual
abelianization calculation for a punctured-torus bundle. -/
theorem torsionLattice_natCard (d : ℕ)
    (hdet : (sisterMonodromy ^ d - 1).det ≠ 0) :
    Nat.card (TorsionLattice d) =
      (sisterMonodromy ^ d - 1).det.natAbs := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := sisterMonodromy ^ d - 1
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' A
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    simpa only [f, LinearMap.det_toLin', A] using hdet
  let e : (Fin 2 → ℤ) ≃+ f.range :=
    AddMonoidHom.ofInjective (f := f.toAddMonoidHom) hf
  have hcomp : f.range.subtype ∘ₗ
      (e : (Fin 2 → ℤ) →+ f.range).toIntLinearMap = f := by
    ext x i
    rfl
  have hcard := Submodule.natAbs_det_equiv f.range e
  rw [hcomp, LinearMap.det_toLin'] at hcard
  exact hcard.symm

theorem torsionLattice_natCard_gt_five {d : ℕ} (hd : 3 ≤ d) :
    5 < Nat.card (TorsionLattice d) := by
  rw [torsionLattice_natCard d
    (sisterMonodromy_pow_sub_one_det_ne_zero hd)]
  exact sisterMonodromy_pow_sub_one_det_natAbs_gt_five hd

/-- The same additive lattice quotient, regarded as a commutative
multiplicative group so it can serve directly as a finite group quotient. -/
abbrev TorsionQuotient (d : ℕ) := Multiplicative (TorsionLattice d)

theorem torsionQuotient_finite {d : ℕ} (hd : 3 ≤ d) :
    Finite (TorsionQuotient d) := by
  exact @Finite.of_injective (TorsionQuotient d) (TorsionLattice d)
    (torsionLattice_finite hd) Multiplicative.toAdd
    Multiplicative.toAdd.injective

theorem torsionQuotient_natCard_gt_five {d : ℕ} (hd : 3 ≤ d) :
    5 < Nat.card (TorsionQuotient d) := by
  calc
    5 < Nat.card (TorsionLattice d) := torsionLattice_natCard_gt_five hd
    _ = Nat.card (TorsionQuotient d) :=
      Nat.card_congr Multiplicative.ofAdd

end

end Submission.SisterBundleCyclicCovers
