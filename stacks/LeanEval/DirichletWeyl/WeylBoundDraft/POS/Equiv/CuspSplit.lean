module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GaussianLatticeBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSelectedDilation
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitAssemble
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplitSep

set_option maxSynthPendingDepth 3

/-!
# EQ-D2b leaf A: the cusp split of the theta kernel (abstract machinery)

`SplitFn f Ka Kb C c Y` says that `f z τ` has the cusp-split shape of `IsCuspSplit` (with the fixed exponent `k = 2`):
`f z τ = Ka τ + Im z · Kb τ + O(v² e^{-c Im z})` for `τ ∈ fdo`, `v ≤ Im z`, and `|f z τ| ≤ C (Im z · v)²` for `v > Im z`.
`HasSplit f` is its existential closure; it is closed under finite linear combinations.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory Set Filter
open scoped MatrixGroups

/-- The parity-`b` projected vector theta kernel `Θ_r(z, τ)` (even resp. odd). -/
def kernelB {q : ℕ} [NeZero q] (b : Bool) (r : VecIndex q) (z τ : ℍ) : ℂ :=
  match b with
  | false => TernaryThetaAffineProjectedKernels.even (q*q) r z τ
  | true => TernaryThetaAffineProjectedKernels.odd (q*q) r z τ

namespace CuspSplit

/-- `f` has the cusp-split shape with data `(Ka, Kb, C, c, Y)` (exponent `k = 2`). -/
def SplitFn (f : ℍ → ℍ → ℂ) (Ka Kb : ℍ → ℂ) (C c Y : ℝ) : Prop :=
  0 ≤ C ∧ 0 < c ∧ Continuous Ka ∧ Continuous Kb ∧
  (∀ τ ∈ ModularGroup.fdo, ‖Ka τ‖ ≤ C * τ.im ^ 2) ∧
  (∀ τ ∈ ModularGroup.fdo, ‖Kb τ‖ ≤ C * τ.im ^ 2) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
    ‖f z τ - Ka τ - (z.im : ℂ) * Kb τ‖ ≤ C * τ.im ^ 2 * Real.exp (-c * z.im)) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, z.im < τ.im → ‖f z τ‖ ≤ C * (z.im * τ.im) ^ 2)

/-- Existential closure of `SplitFn`. -/
def HasSplit (f : ℍ → ℍ → ℂ) : Prop := ∃ Ka Kb C c Y, SplitFn f Ka Kb C c Y

theorem SplitFn.mono {f Ka Kb C c Y} (h : SplitFn f Ka Kb C c Y) {C' c' Y' : ℝ}
    (hC : C ≤ C') (hc' : 0 < c') (hc : c' ≤ c) (hY : Y ≤ Y') : SplitFn f Ka Kb C' c' Y' := by
  obtain ⟨h0, hc0, hKa, hKb, hA, hB, hn, hf⟩ := h
  refine ⟨h0.trans hC, hc', hKa, hKb, fun τ hτ => (hA τ hτ).trans ?_, fun τ hτ => (hB τ hτ).trans ?_,
    fun z hz τ hτ hle => (hn z (hY.trans hz) τ hτ hle).trans ?_,
    fun z hz τ hτ hlt => (hf z (hY.trans hz) τ hτ hlt).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC (by positivity)
  · exact mul_le_mul_of_nonneg_right hC (by positivity)
  · have : Real.exp (-c * z.im) ≤ Real.exp (-c' * z.im) :=
      Real.exp_le_exp.mpr (by nlinarith [z.im_pos])
    have hp : 0 ≤ τ.im ^ 2 := by positivity
    calc C * τ.im ^ 2 * Real.exp (-c * z.im) ≤ C' * τ.im ^ 2 * Real.exp (-c * z.im) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hp) (Real.exp_pos _).le
      _ ≤ C' * τ.im ^ 2 * Real.exp (-c' * z.im) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (h0.trans hC) hp)
  · exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem HasSplit.add {f g : ℍ → ℍ → ℂ} (hf : HasSplit f) (hg : HasSplit g) :
    HasSplit (fun z τ => f z τ + g z τ) := by
  obtain ⟨Ka, Kb, C, c, Y, h⟩ := hf
  obtain ⟨Ka', Kb', C', c', Y', h'⟩ := hg
  have h1 := h.mono (C' := C + C') (c' := min c c') (Y' := max Y Y') (by linarith [h'.1])
    (lt_min h.2.1 h'.2.1) (min_le_left _ _) (le_max_left _ _)
  have h2 := h'.mono (C' := C + C') (c' := min c c') (Y' := max Y Y') (by linarith [h.1])
    (lt_min h.2.1 h'.2.1) (min_le_right _ _) (le_max_right _ _)
  obtain ⟨h0, hc0, hKa, hKb, hA, hB, hn, hf⟩ := h1
  obtain ⟨-, -, hKa', hKb', hA', hB', hn', hf'⟩ := h2
  refine ⟨fun τ => Ka τ + Ka' τ, fun τ => Kb τ + Kb' τ, 2 * (C + C'), min c c', max Y Y',
    by linarith, hc0, hKa.add hKa', hKb.add hKb', ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (norm_add_le _ _).trans (by linarith [hA τ hτ, hA' τ hτ])
  · intro τ hτ
    exact (norm_add_le _ _).trans (by linarith [hB τ hτ, hB' τ hτ])
  · intro z hz τ hτ hle
    have e : f z τ + g z τ - (Ka τ + Ka' τ) - (z.im : ℂ) * (Kb τ + Kb' τ) =
        (f z τ - Ka τ - (z.im : ℂ) * Kb τ) + (g z τ - Ka' τ - (z.im : ℂ) * Kb' τ) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [hn z hz τ hτ hle, hn' z hz τ hτ hle])
  · intro z hz τ hτ hlt
    exact (norm_add_le _ _).trans (by linarith [hf z hz τ hτ hlt, hf' z hz τ hτ hlt])

theorem HasSplit.zero : HasSplit (fun _ _ => (0 : ℂ)) :=
  ⟨fun _ => 0, fun _ => 0, 0, 1, 0, by
    refine ⟨le_rfl, one_pos, continuous_const, continuous_const, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp <;> positivity⟩

theorem HasSplit.smul {f : ℍ → ℍ → ℂ} (a : ℂ) (hf : HasSplit f) :
    HasSplit (fun z τ => a * f z τ) := by
  obtain ⟨Ka, Kb, C, c, Y, h⟩ := hf
  obtain ⟨h0, hc0, hKa, hKb, hA, hB, hn, hf⟩ := h
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  refine ⟨fun τ => a * Ka τ, fun τ => a * Kb τ, ‖a‖ * C, c, Y, mul_nonneg ha h0, hc0,
    continuous_const.mul hKa, continuous_const.mul hKb, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA τ hτ) ha
  · intro τ hτ
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB τ hτ) ha
  · intro z hz τ hτ hle
    have e : a * f z τ - a * Ka τ - (z.im : ℂ) * (a * Kb τ) = a * (f z τ - Ka τ - (z.im : ℂ) * Kb τ) := by
      ring
    rw [e, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hn z hz τ hτ hle) ha).trans_eq (by ring)
  · intro z hz τ hτ hlt
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf z hz τ hτ hlt) ha

theorem HasSplit.sum {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℍ → ℂ} (h : ∀ i ∈ s, HasSplit (f i)) :
    HasSplit (fun z τ => ∑ i ∈ s, f i z τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSplit.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem HasSplit.congr {f g : ℍ → ℍ → ℂ} (hf : HasSplit f) (h : ∀ z τ, f z τ = g z τ) : HasSplit g := by
  have : f = g := funext fun z => funext fun τ => h z τ
  exact this ▸ hf

/-! ### The abstract lattice sum with an isotropic direction -/

/-- An affine parametrisation `n ↦ p0 + n₀ f₁ + n₁ f₂ + n₂ m e` (`e = (0,1,0)` the isotropic direction of the
cusp `∞`) of a lattice coset in the trace-zero quadratic space, with the rationality-type hypotheses that are needed
for the Poisson summation along `e`: the map `(n₀,n₁) ↦ (P₀, P₂)` is injective and the transversal coordinate
`P₂` is bounded away from `0` unless it vanishes. -/
structure CuspParam where
  p0 : Fin 3 → ℝ
  f1 : Fin 3 → ℝ
  f2 : Fin 3 → ℝ
  m : ℝ
  m_pos : 0 < m
  det_ne : f1 0 * f2 2 - f1 2 * f2 0 ≠ 0
  disc : ∃ δ : ℝ, 0 < δ ∧ ∀ n : Fin 3 → ℤ,
    (p0 + (n 0 : ℝ) • f1 + (n 1 : ℝ) • f2) 2 = 0 ∨ δ ≤ |(p0 + (n 0 : ℝ) • f1 + (n 1 : ℝ) • f2) 2|

namespace CuspParam

/-- The lattice points. -/
def pt (D : CuspParam) (n : Fin 3 → ℤ) : Fin 3 → ℝ :=
  D.p0 + (n 0 : ℝ) • D.f1 + (n 1 : ℝ) • D.f2 + ((n 2 : ℝ) * D.m) • ![0, 1, 0]

/-- The normalised theta sum of parity `ε` over the parametrised coset, evaluated at `(z, τ)`. -/
def thetaAbs (D : CuspParam) (ε : Bool) (z τ : ℍ) : ℂ :=
  (nrm ε τ : ℂ) * ∑' n : Fin 3 → ℤ, testFn ε z τ (D.pt n)

/-- The summand of `mainSum`. -/
def mainTerm (D : CuspParam) (τ : ℍ) (n : ℤ × ℤ) : ℂ :=
  if D.pt ![n.1, n.2, 0] 2 = 0 then
    Complex.exp (2 * Real.pi * Complex.I * (τ.re : ℂ) * ((D.pt ![n.1, n.2, 0] 0 : ℝ) : ℂ) ^ 2 -
      2 * Real.pi * (τ.im : ℂ) * ((D.pt ![n.1, n.2, 0] 0 : ℝ) : ℂ) ^ 2) else 0

/-- The isotropic rows `P₂ = 0` (with `n₂ = 0`): the Poisson main-term sum
`Σ e(u P₀²) e^{-2π v P₀²}` over `(n₀, n₁) ∈ ℤ²` with `P₂(n₀,n₁) = 0`. -/
def mainSum (D : CuspParam) (τ : ℍ) : ℂ := ∑' n : ℤ × ℤ, D.mainTerm τ n

/-- The `y`-linear Poisson main term `K₀ᵇ`: `(1/m) · mainSum` in the even case, `0` in the odd case (the odd
polynomial integrates to `0` against the centred Gaussian). -/
def Kmain (D : CuspParam) (ε : Bool) (τ : ℍ) : ℂ :=
  match ε with
  | false => ((1 / D.m : ℝ) : ℂ) * D.mainSum τ
  | true => 0

end CuspParam

/-! ### Part I: analytic core (abstract lattice, rows, Poisson) -/

namespace CuspParam

/-- The coordinates of a row `r = (n₀, n₁)`. -/
def rP0 (D : CuspParam) (r : ℤ × ℤ) : ℝ := D.p0 0 + r.1 * D.f1 0 + r.2 * D.f2 0
def rA (D : CuspParam) (r : ℤ × ℤ) : ℝ := D.p0 1 + r.1 * D.f1 1 + r.2 * D.f2 1
def rP2 (D : CuspParam) (r : ℤ × ℤ) : ℝ := D.p0 2 + r.1 * D.f1 2 + r.2 * D.f2 2

lemma pt_eq (D : CuspParam) (n : Fin 3 → ℤ) :
    D.pt n = ![D.rP0 (n 0, n 1), D.rA (n 0, n 1) + (n 2 : ℝ) * D.m, D.rP2 (n 0, n 1)] := by
  ext i
  fin_cases i <;> simp [pt, rP0, rA, rP2]

/-- `Fin 3 → ℤ ≃ (ℤ × ℤ) × ℤ` (rows and the isotropic coordinate). -/
def rowEquiv : (ℤ × ℤ) × ℤ ≃ (Fin 3 → ℤ) where
  toFun p := ![p.1.1, p.1.2, p.2]
  invFun n := ((n 0, n 1), n 2)
  left_inv p := by simp
  right_inv n := by ext i; fin_cases i <;> simp

end CuspParam

/-- **(I.near)** Poisson summation along the isotropic direction: for `v ≤ y` the theta sum equals `y · Kmain`
up to `O(v² e^{-c y})`, uniformly in `Re z` and `τ ∈ fdo`.  (Route: `jacobiTheta₂_functional_equation` per row
`(n₀, n₁)`; the rows with `P₂ ≠ 0` and the Poisson frequencies `k ≠ 0` are `O(e^{-c y})` since `v ≤ y`, `v ≥ √3/2`.) -/
theorem thetaAbs_near (D : CuspParam) (ε : Bool) :
    ∃ C c Y : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
      ‖D.thetaAbs ε z τ - 0 - (z.im : ℂ) * D.Kmain ε τ‖ ≤ C * τ.im ^ 2 * Real.exp (-c * z.im) := by
  obtain ⟨δ, hδ, hdisc0⟩ := D.disc
  have hdisc : ∀ r : ℤ × ℤ, D.rP2 r = 0 ∨ δ ≤ |D.rP2 r| := by
    intro r
    have := hdisc0 ![r.1, r.2, 0]
    simpa [CuspParam.rP2] using this
  obtain ⟨e, he, hsep⟩ := sep_rows (c0 := D.p0 0) (c2 := D.p0 2) (h0 := D.f1 0) (h1 := D.f2 0)
    (g0 := D.f1 2) (g1 := D.f2 2) hδ D.det_ne (fun r => hdisc r)
  obtain ⟨C, c, Y, hC, hc, h⟩ := near_abstract D.m_pos he hδ D.rP0 D.rP2 D.rA hsep hdisc ε
  refine ⟨C, c, Y, hC, hc, fun z hz τ hτ hle => ?_⟩
  have hv : Real.sqrt 3 / 2 ≤ τ.im := by
    have := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
    have h2 : Real.sqrt 3 ≤ 2 * τ.im :=
      Real.sqrt_le_iff.mpr ⟨by nlinarith [τ.im_pos], by nlinarith⟩
    linarith
  have key := h z τ hz hv hle
  have hθ : D.thetaAbs ε z τ = (nrm ε τ : ℂ) *
      ∑' p : (ℤ × ℤ) × ℤ, testFn ε z τ ![D.rP0 p.1, D.rA p.1 + (p.2 : ℝ) * D.m, D.rP2 p.1] := by
    unfold CuspParam.thetaAbs
    congr 1
    rw [← (CuspParam.rowEquiv).tsum_eq]
    congr 1; funext p
    rw [CuspParam.pt_eq]
    simp [CuspParam.rowEquiv]
  have hK : D.Kmain ε τ = mainK ε τ D.m D.rP0 D.rP2 := by
    cases ε
    · simp only [CuspParam.Kmain, mainK, CuspParam.mainSum]
      congr 2
      funext n
      unfold CuspParam.mainTerm
      simp [CuspParam.pt_eq, CuspParam.rP0, CuspParam.rP2]
    · rfl
  rw [hθ, hK, sub_zero]
  exact key

namespace CuspParam

lemma pt_zero (D : CuspParam) (x y : ℤ) :
    D.pt ![x, y, 0] 0 = D.p0 0 + (x : ℝ) * D.f1 0 + (y : ℝ) * D.f2 0 := by
  simp [pt]

lemma pt_two (D : CuspParam) (x y : ℤ) :
    D.pt ![x, y, 0] 2 = D.p0 2 + (x : ℝ) * D.f1 2 + (y : ℝ) * D.f2 2 := by
  simp [pt]

lemma norm_mainTerm (D : CuspParam) (τ : ℍ) (n : ℤ × ℤ) :
    ‖D.mainTerm τ n‖ =
      if D.pt ![n.1, n.2, 0] 2 = 0 then Real.exp (-(2 * Real.pi * τ.im * D.pt ![n.1, n.2, 0] 0 ^ 2))
      else 0 := by
  unfold mainTerm
  split_ifs
  · rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  · simp

lemma continuous_mainTerm (D : CuspParam) (n : ℤ × ℤ) : Continuous (fun τ : ℍ => D.mainTerm τ n) := by
  unfold mainTerm
  split_ifs
  · fun_prop
  · fun_prop

lemma summable_gauss_int (κ : ℝ) (hκ : 0 < κ) (c : ℤ) :
    Summable (fun k : ℤ => Real.exp (-κ * ((k - c : ℤ) : ℝ) ^ 2)) := by
  have key : Summable (fun k : ℕ => Real.exp (-κ * (k : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos (-κ)).le
        (by have := Real.exp_lt_exp.mpr (show -κ < 0 by linarith); rwa [Real.exp_zero] at this)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    nlinarith
  have h0 : Summable (fun k : ℤ => Real.exp (-κ * (k : ℝ) ^ 2)) := by
    refine (summable_int_iff_summable_nat_and_neg).2 ⟨key, ?_⟩
    simpa using key
  exact (Equiv.subRight c).summable_iff.mpr h0

/-- Locally uniform Gaussian majorant of the terms of `mainSum`. -/
lemma exists_majorant (D : CuspParam) {v0 : ℝ} (hv0 : 0 < v0) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧ ∀ τ : ℍ, v0 ≤ τ.im → ∀ n, ‖D.mainTerm τ n‖ ≤ u n := by
  by_cases hS : ∃ n0 : ℤ × ℤ, D.pt ![n0.1, n0.2, 0] 2 = 0
  · obtain ⟨n0, hn0⟩ := hS
    set K : ℝ := (D.f1 2 ^ 2 + D.f2 2 ^ 2) / (D.f1 0 * D.f2 2 - D.f1 2 * D.f2 0) ^ 2 + 1 with hK
    have hdet := D.det_ne
    have hKpos : 0 < K := by
      have : 0 ≤ (D.f1 2 ^ 2 + D.f2 2 ^ 2) / (D.f1 0 * D.f2 2 - D.f1 2 * D.f2 0) ^ 2 := by positivity
      linarith
    set κ : ℝ := Real.pi * v0 / K with hκ
    have hκpos : 0 < κ := by positivity
    set a0 : ℝ := D.pt ![n0.1, n0.2, 0] 0
    refine ⟨fun n => Real.exp (2 * Real.pi * v0 * a0 ^ 2) *
      (Real.exp (-κ * ((n.1 - n0.1 : ℤ) : ℝ) ^ 2) * Real.exp (-κ * ((n.2 - n0.2 : ℤ) : ℝ) ^ 2)), ?_, ?_⟩
    · exact ((summable_gauss_int κ hκpos n0.1).mul_of_nonneg (summable_gauss_int κ hκpos n0.2)
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
    · intro τ hτ n
      rw [norm_mainTerm]
      split_ifs with hn
      · beta_reduce
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        set a : ℝ := D.pt ![n.1, n.2, 0] 0
        rw [pt_two] at hn hn0
        have ha : a = D.p0 0 + (n.1 : ℝ) * D.f1 0 + (n.2 : ℝ) * D.f2 0 := pt_zero D n.1 n.2
        have ha0 : a0 = D.p0 0 + (n0.1 : ℝ) * D.f1 0 + (n0.2 : ℝ) * D.f2 0 := pt_zero D n0.1 n0.2
        set d1 : ℝ := ((n.1 - n0.1 : ℤ) : ℝ)
        set d2 : ℝ := ((n.2 - n0.2 : ℤ) : ℝ)
        have e2 : d1 * D.f1 2 + d2 * D.f2 2 = 0 := by
          simp only [d1, d2]; push_cast; linarith
        have eA : d1 * D.f1 0 + d2 * D.f2 0 = a - a0 := by
          simp only [d1, d2]; push_cast; rw [ha, ha0]; ring
        set Δ := D.f1 0 * D.f2 2 - D.f1 2 * D.f2 0
        have h1 : d1 * Δ = D.f2 2 * (a - a0) := by
          rw [← eA]; simp only [Δ]; linear_combination (-D.f2 0) * e2
        have h2 : d2 * Δ = -(D.f1 2) * (a - a0) := by
          rw [← eA]; simp only [Δ]; linear_combination (D.f1 0) * e2
        have hΔ : Δ ≠ 0 := hdet
        have hd : d1 ^ 2 + d2 ^ 2 = (K - 1) * (a - a0) ^ 2 := by
          have e1 : d1 = D.f2 2 * (a - a0) / Δ := by field_simp; linarith
          have e2' : d2 = -(D.f1 2) * (a - a0) / Δ := by field_simp; linarith
          rw [e1, e2', hK]; field_simp; ring
        have hd2 : d1 ^ 2 + d2 ^ 2 ≤ K * (2 * (a ^ 2 + a0 ^ 2)) := by
          rw [hd]
          have : 0 ≤ (a - a0) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg (a + a0)]
        have hκd : κ * (d1 ^ 2 + d2 ^ 2) ≤ 2 * Real.pi * v0 * (a ^ 2 + a0 ^ 2) := by
          calc κ * (d1 ^ 2 + d2 ^ 2) ≤ κ * (K * (2 * (a ^ 2 + a0 ^ 2))) :=
                mul_le_mul_of_nonneg_left hd2 hκpos.le
            _ = 2 * Real.pi * v0 * (a ^ 2 + a0 ^ 2) := by rw [hκ]; field_simp
        have hv : v0 * a ^ 2 ≤ τ.im * a ^ 2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
        have hpi := Real.pi_pos
        nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
      · positivity
  · push Not at hS
    exact ⟨0, summable_zero, fun τ _ n => by simp [norm_mainTerm, hS n]⟩

end CuspParam

/-- **(I.K)** The main term `Kmain` is continuous and polynomially bounded on `fdo`. -/
theorem Kmain_cont_bound (D : CuspParam) (ε : Bool) :
    Continuous (D.Kmain ε) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ ModularGroup.fdo, ‖D.Kmain ε τ‖ ≤ C * τ.im ^ 2 := by
  cases ε
  · have hcont : Continuous D.mainSum := by
      rw [continuous_iff_continuousAt]
      intro τ
      obtain ⟨u, hu, hb⟩ := D.exists_majorant (half_pos τ.im_pos)
      have hopen : IsOpen {σ : ℍ | τ.im / 2 < σ.im} :=
        isOpen_lt continuous_const UpperHalfPlane.continuous_im
      have hmem : τ ∈ {σ : ℍ | τ.im / 2 < σ.im} := by
        show τ.im / 2 < τ.im
        linarith [τ.im_pos]
      have := continuousOn_tsum (fun n => (D.continuous_mainTerm n).continuousOn) hu
        (fun n σ hσ => hb σ (le_of_lt hσ) n)
      exact this.continuousAt (hopen.mem_nhds hmem)
    refine ⟨continuous_const.mul hcont, ?_⟩
    obtain ⟨u, hu, hb⟩ := D.exists_majorant (v0 := 1 / 2) (by norm_num)
    have hU : 0 ≤ ∑' n, u n := tsum_nonneg fun n => (norm_nonneg _).trans (hb UpperHalfPlane.I (by simp; norm_num) n)
    refine ⟨4 * (1 / D.m) * ∑' n, u n, by have := D.m_pos; positivity, fun τ hτ => ?_⟩
    have him : 1 / 2 ≤ τ.im := by
      obtain ⟨h1, h2⟩ := hτ
      have hre : τ.re ^ 2 < 1 / 4 := by
        have : |(τ : ℂ).re| < 1 / 2 := h2
        nlinarith [abs_nonneg τ.re, sq_abs τ.re]
      have : 1 < τ.re ^ 2 + τ.im ^ 2 := by
        simpa [Complex.normSq_apply, pow_two] using h1
      by_contra hlt
      push Not at hlt
      nlinarith [τ.im_pos]
    have hs : ‖D.mainSum τ‖ ≤ ∑' n, u n :=
      tsum_of_norm_bounded hu.hasSum fun n => hb τ him n
    have : ‖D.Kmain false τ‖ ≤ (1 / D.m) * ∑' n, u n := by
      simp only [CuspParam.Kmain, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by have := D.m_pos; positivity)]
      exact mul_le_mul_of_nonneg_left hs (by have := D.m_pos; positivity)
    refine this.trans ?_
    have hv : 1 / 4 ≤ τ.im ^ 2 := by nlinarith
    have hc : 0 ≤ (1 / D.m) * ∑' n, u n := by have := D.m_pos; positivity
    nlinarith
  · exact ⟨(continuous_const : Continuous fun _ : ℍ => (0 : ℂ)), 0, le_rfl, fun τ _ => by simp [CuspParam.Kmain]⟩

/-! ### Crude bounds for `Im τ > Im z` -/

theorem far_norm_scalarTerm (z : ℍ) (u v : ℝ) (w : Fin 3 → ℝ) :
    ‖TernaryThetaPartialDerivatives.scalarTerm z u v w‖ =
      Real.exp (-(2 * Real.pi) * TernaryThetaMajorant.majorant z w * v) := by
  unfold TernaryThetaPartialDerivatives.scalarTerm
  rw [Complex.norm_exp]
  congr 1
  simp [TernaryThetaPartialDerivatives.uFactor, TernaryThetaPartialDerivatives.vFactor]

/-- Pointwise Gaussian majorant of the test functions, for `Im τ ≥ 1`. -/
theorem norm_testFn_le (ε : Bool) (z τ : ℍ) (w : Fin 3 → ℝ) (hv : 1 ≤ τ.im) :
    ‖testFn ε z τ w‖ ≤ Real.exp (-Real.pi * τ.im * TernaryThetaMajorant.majorant z w) := by
  have hM := TernaryThetaMajorant.nonneg z w
  have hπ := Real.pi_pos
  set M := TernaryThetaMajorant.majorant z w with hMdef
  have hg : ‖TernaryThetaPartialDerivatives.scalarTerm z τ.re τ.im w‖ = Real.exp (-(2 * Real.pi) * M * τ.im) :=
    far_norm_scalarTerm z _ _ _
  cases ε
  · show ‖TernaryThetaSchwartz.gaussian z τ w‖ ≤ _
    rw [TernaryThetaSchwartz.gaussian_apply, hg]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hM (sub_nonneg.2 hv), mul_nonneg hM hπ.le, mul_nonneg (mul_nonneg hM hπ.le) (sub_nonneg.2 hv)]
  · show ‖TernaryThetaOddSchwartz.test z τ w‖ ≤ _
    rw [TernaryThetaOddSchwartz.test_apply, norm_mul, hg, Complex.norm_real, Real.norm_eq_abs]
    have hy := z.im_pos
    have hneg : |TernaryThetaOddSchwartz.negative z w| ≤ 1 + M := by
      rw [TernaryThetaOddSchwartz.negative_formula, hMdef, TernaryThetaCoordinates.majorant_coordinates]
      set Q := (w 1 + 2 * z.re * w 0 - z.re ^ 2 * w 2) / z.im with hQ
      set R := z.im * w 2 with hR
      have e1 : (w 1 + 2 * z.re * w 0 - z.re ^ 2 * w 2) ^ 2 / (2 * z.im ^ 2) = Q ^ 2 / 2 := by
        rw [hQ]; field_simp
      have e2 : z.im ^ 2 * w 2 ^ 2 / 2 = R ^ 2 / 2 := by rw [hR]; ring
      have hP : 0 ≤ (w 0 - z.re * w 2) ^ 2 := sq_nonneg _
      rw [e1, e2]
      have hMM : (Q - R) ^ 2 ≤ 4 * ((w 0 - z.re * w 2) ^ 2 + Q ^ 2 / 2 + R ^ 2 / 2) := by
        nlinarith [sq_nonneg (Q + R)]
      have h1 : (Q - R) ^ 2 ≤ (1 + ((w 0 - z.re * w 2) ^ 2 + Q ^ 2 / 2 + R ^ 2 / 2)) ^ 2 := by
        nlinarith [sq_nonneg (1 - ((w 0 - z.re * w 2) ^ 2 + Q ^ 2 / 2 + R ^ 2 / 2))]
      exact abs_le_of_sq_le_sq h1 (by nlinarith [sq_nonneg Q, sq_nonneg R])
    have hexp : (1 + M) * Real.exp (-(2 * Real.pi) * M * τ.im) ≤ Real.exp (-Real.pi * τ.im * M) := by
      have h1 : 1 + Real.pi * M ≤ Real.exp (Real.pi * M) := by linarith [Real.add_one_le_exp (Real.pi * M)]
      have h2 : Real.exp (-(2 * Real.pi) * M * τ.im) ≤ Real.exp (-Real.pi * τ.im * M) * Real.exp (-(Real.pi * M)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (mul_nonneg hM hπ.le) (sub_nonneg.2 hv)]
      have h3 : (1 + M) * Real.exp (-(Real.pi * M)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        nlinarith [mul_nonneg hM (sub_nonneg.2 (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi))]
      calc (1 + M) * Real.exp (-(2 * Real.pi) * M * τ.im)
          ≤ (1 + M) * (Real.exp (-Real.pi * τ.im * M) * Real.exp (-(Real.pi * M))) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = Real.exp (-Real.pi * τ.im * M) * ((1 + M) * Real.exp (-(Real.pi * M))) := by ring
        _ ≤ Real.exp (-Real.pi * τ.im * M) * 1 :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = _ := by rw [mul_one]
    exact (mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le).trans hexp

theorem nrm_nonneg (ε : Bool) (τ : ℍ) : 0 ≤ nrm ε τ := by
  cases ε
  · exact Real.sqrt_nonneg _
  · exact Real.rpow_nonneg τ.im_pos.le _

theorem nrm_le (ε : Bool) (τ : ℍ) (hv : 1 ≤ τ.im) : nrm ε τ ≤ τ.im ^ 2 := by
  cases ε
  · calc Real.sqrt τ.im ≤ τ.im := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      _ ≤ τ.im ^ 2 := by nlinarith
  · calc τ.im ^ (3 / 2 : ℝ) ≤ τ.im ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      _ = τ.im ^ 2 := by norm_cast

/-- The splitting `(ℤ × ℤ) × ℤ ≃ (Fin 3 → ℤ)`. -/
def prodEquivFin3 : (ℤ × ℤ) × ℤ ≃ (Fin 3 → ℤ) where
  toFun p := ![p.1.1, p.1.2, p.2]
  invFun n := ((n 0, n 1), n 2)
  left_inv p := by simp
  right_inv n := by
    funext i; fin_cases i <;> simp

theorem CuspParam.far_pt_zero (D : CuspParam) (n : Fin 3 → ℤ) :
    D.pt n 0 = D.p0 0 + n 0 * D.f1 0 + n 1 * D.f2 0 := by
  simp [CuspParam.pt]

theorem CuspParam.far_pt_one (D : CuspParam) (n : Fin 3 → ℤ) :
    D.pt n 1 = D.p0 1 + n 0 * D.f1 1 + n 1 * D.f2 1 + D.m * n 2 := by
  simp [CuspParam.pt]; ring

theorem CuspParam.far_pt_two (D : CuspParam) (n : Fin 3 → ℤ) :
    D.pt n 2 = D.p0 2 + n 0 * D.f1 2 + n 1 * D.f2 2 := by
  simp [CuspParam.pt]

theorem exponent_aux {v y P0 P1 P2 : ℝ} (hv : 1 ≤ v) (hy : 1 ≤ y) :
    -Real.pi * v * (P0 ^ 2 + P1 ^ 2 / (2 * y ^ 2) + y ^ 2 * P2 ^ 2 / 2) ≤
      -(P0 ^ 2 + P2 ^ 2) + -(Real.pi * v / (2 * y ^ 2)) * P1 ^ 2 := by
  have hπ := Real.pi_gt_three
  have hy0 : 0 < y := by linarith
  have h1 : P0 ^ 2 ≤ Real.pi * v * P0 ^ 2 := by
    nlinarith [sq_nonneg P0, mul_nonneg (sq_nonneg P0) (by nlinarith : 0 ≤ Real.pi * v - 1)]
  have h2 : P2 ^ 2 ≤ Real.pi * v * (y ^ 2 * P2 ^ 2 / 2) := by
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    have hvy : 1 ≤ v * y ^ 2 := by nlinarith
    have : 1 ≤ Real.pi * v * y ^ 2 / 2 := by nlinarith
    nlinarith [sq_nonneg P2, mul_nonneg (sq_nonneg P2) (sub_nonneg.2 this)]
  have key : Real.pi * v * (P1 ^ 2 / (2 * y ^ 2)) = Real.pi * v / (2 * y ^ 2) * P1 ^ 2 := by ring
  nlinarith

/-- The Gaussian majorant sum along the affine lattice: for `1 ≤ Im z < Im τ`,
`∑ₙ exp(-π Im τ · majorant z (pt n)) ≤ K · Im z`. -/
theorem far_gauss_sum (D : CuspParam) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z τ : ℍ, 1 ≤ z.im → z.im < τ.im →
    Summable (fun n : Fin 3 → ℤ => Real.exp (-Real.pi * τ.im * TernaryThetaMajorant.majorant z (D.pt n))) ∧
    ∑' n : Fin 3 → ℤ, Real.exp (-Real.pi * τ.im * TernaryThetaMajorant.majorant z (D.pt n)) ≤ K * z.im := by
  obtain ⟨δ, hδ, hdisc⟩ := D.disc
  have hd : ∀ n0 n1 : ℤ, D.p0 2 + n0 * D.f1 2 + n1 * D.f2 2 = 0 ∨
      δ ≤ |D.p0 2 + n0 * D.f1 2 + n1 * D.f2 2| := by
    intro n0 n1
    have := hdisc ![n0, n1, 0]
    simpa using this
  obtain ⟨K, hK0, hK⟩ := GaussBounds.lattice3d_bound (A0 := D.f1 0) (B0 := D.f2 0) (C0 := D.p0 0)
    (A2 := D.f1 2) (B2 := D.f2 2) (C2 := D.p0 2) D.det_ne hδ hd D.m_pos
  have hθ := GaussBounds.θ0_nonneg
  have hm := D.m_pos
  refine ⟨K * (2 * GaussBounds.θ0 * (1 + 2 / D.m)), by positivity, ?_⟩
  intro z τ hy1 hlt
  have hv1 : 1 ≤ τ.im := hy1.trans hlt.le
  set x := z.re
  set y := z.im
  set v := τ.im
  have hy0 : 0 < y := z.im_pos
  have hv0 : 0 < v := τ.im_pos
  set a : ℝ := Real.pi * v / (2 * y ^ 2) with ha
  have ha0 : 0 < a := by positivity
  set s : ℤ × ℤ → ℝ := fun q => (D.p0 1 + q.1 * D.f1 1 + q.2 * D.f2 1) +
    2 * x * (D.p0 0 + q.1 * D.f1 0 + q.2 * D.f2 0) - x ^ 2 * (D.p0 2 + q.1 * D.f1 2 + q.2 * D.f2 2) with hs
  obtain ⟨hHs, hHt⟩ := hK x a s ha0
  -- pointwise bound
  set g : (Fin 3 → ℤ) → ℝ := fun n => Real.exp (-Real.pi * v * TernaryThetaMajorant.majorant z (D.pt n)) with hg
  have hgH : ∀ p : (ℤ × ℤ) × ℤ, g (prodEquivFin3 p) ≤ Real.exp (-((D.p0 0 + p.1.1 * D.f1 0 + p.1.2 * D.f2 0 -
        x * (D.p0 2 + p.1.1 * D.f1 2 + p.1.2 * D.f2 2)) ^ 2 + (D.p0 2 + p.1.1 * D.f1 2 + p.1.2 * D.f2 2) ^ 2)) *
        Real.exp (-a * (s p.1 + D.m * p.2) ^ 2) := by
    intro p
    rw [← Real.exp_add]
    simp only [hg]
    apply Real.exp_le_exp.mpr
    rw [TernaryThetaCoordinates.majorant_coordinates]
    have e0 : D.pt (prodEquivFin3 p) 0 = D.p0 0 + p.1.1 * D.f1 0 + p.1.2 * D.f2 0 := by
      rw [D.far_pt_zero]; simp [prodEquivFin3]
    have e1 : D.pt (prodEquivFin3 p) 1 = D.p0 1 + p.1.1 * D.f1 1 + p.1.2 * D.f2 1 + D.m * p.2 := by
      rw [D.far_pt_one]; simp [prodEquivFin3]
    have e2 : D.pt (prodEquivFin3 p) 2 = D.p0 2 + p.1.1 * D.f1 2 + p.1.2 * D.f2 2 := by
      rw [D.far_pt_two]; simp [prodEquivFin3]
    rw [e0, e1, e2]
    have hP1 : D.p0 1 + p.1.1 * D.f1 1 + p.1.2 * D.f2 1 + D.m * p.2 +
        2 * x * (D.p0 0 + p.1.1 * D.f1 0 + p.1.2 * D.f2 0) -
        x ^ 2 * (D.p0 2 + p.1.1 * D.f1 2 + p.1.2 * D.f2 2) = s p.1 + D.m * p.2 := by
      simp only [hs]; ring
    rw [hP1]
    exact exponent_aux hv1 hy1
  have hSg : Summable (g ∘ prodEquivFin3) :=
    Summable.of_nonneg_of_le (fun p => (Real.exp_pos _).le) hgH hHs
  have hSg' : Summable g := prodEquivFin3.summable_iff.mp hSg
  have htsum : ∑' n, g n ≤ K * (2 * GaussBounds.θ0 * (1 + 1 / Real.sqrt (a * D.m ^ 2 / Real.pi))) := by
    rw [← prodEquivFin3.tsum_eq g]
    exact (Summable.tsum_le_tsum hgH hSg hHs).trans hHt
  -- the size of the third-direction sum
  have hT : 1 / Real.sqrt (a * D.m ^ 2 / Real.pi) ≤ 2 * y / D.m := by
    have hsq : D.m / (2 * y) ≤ Real.sqrt (a * D.m ^ 2 / Real.pi) := by
      apply Real.le_sqrt_of_sq_le
      have : a * D.m ^ 2 / Real.pi = v * D.m ^ 2 / (2 * y ^ 2) := by rw [ha]; field_simp
      rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg D.m, mul_nonneg (sq_nonneg D.m) (sq_nonneg y), mul_nonneg (mul_nonneg (sq_nonneg D.m) (sq_nonneg y)) (sub_nonneg.2 hv1)]
    calc 1 / Real.sqrt (a * D.m ^ 2 / Real.pi) ≤ 1 / (D.m / (2 * y)) :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = 2 * y / D.m := by field_simp
  have hT' : 1 + 1 / Real.sqrt (a * D.m ^ 2 / Real.pi) ≤ (1 + 2 / D.m) * y := by
    have : (1 + 2 / D.m) * y = y + 2 * y / D.m := by ring
    linarith
  refine ⟨hSg', ?_⟩
  have hθ' : 0 ≤ 2 * GaussBounds.θ0 := by positivity
  calc ∑' n, g n ≤ K * (2 * GaussBounds.θ0 * (1 + 1 / Real.sqrt (a * D.m ^ 2 / Real.pi))) := htsum
    _ ≤ K * (2 * GaussBounds.θ0 * ((1 + 2 / D.m) * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT' hθ') hK0
    _ = (K * (2 * GaussBounds.θ0 * (1 + 2 / D.m))) * y := by ring

/-- **(I.far)** Crude majorant for `Im τ > Im z`: `|Θ| ≤ C (Im z · Im τ)²`. -/
theorem thetaAbs_far (D : CuspParam) (ε : Bool) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, z.im < τ.im →
      ‖D.thetaAbs ε z τ‖ ≤ C * (z.im * τ.im) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := far_gauss_sum D
  refine ⟨K, 1, hK0, ?_⟩
  intro z hy1 τ _ hlt
  have hv1 : 1 ≤ τ.im := hy1.trans hlt.le
  obtain ⟨hSg', htsum⟩ := hK z τ hy1 hlt
  have hy0 : 0 < z.im := z.im_pos
  have hnorm : ‖∑' n : Fin 3 → ℤ, testFn ε z τ (D.pt n)‖ ≤
      ∑' n : Fin 3 → ℤ, Real.exp (-Real.pi * τ.im * TernaryThetaMajorant.majorant z (D.pt n)) :=
    tsum_of_norm_bounded hSg'.hasSum (fun n => norm_testFn_le ε z τ (D.pt n) hv1)
  have hnrm := nrm_le ε τ hv1
  have hnrm0 := nrm_nonneg ε τ
  unfold CuspParam.thetaAbs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnrm0]
  have hS := hnorm.trans htsum
  have hy2 : z.im ≤ z.im ^ 2 := by nlinarith
  calc nrm ε τ * ‖∑' n : Fin 3 → ℤ, testFn ε z τ (D.pt n)‖
      ≤ τ.im ^ 2 * (K * z.im) :=
        mul_le_mul hnrm hS (norm_nonneg _) (by positivity)
    _ = K * (τ.im ^ 2 * z.im) := by ring
    _ ≤ K * (τ.im ^ 2 * z.im ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy2 (by positivity)) hK0
    _ = _ := by ring

theorem CuspParam.hasSplit (D : CuspParam) (ε : Bool) : HasSplit (fun z τ => D.thetaAbs ε z τ) := by
  obtain ⟨Cn, c, Yn, hCn, hc, hn⟩ := thetaAbs_near D ε
  obtain ⟨hK, CK, hCK, hKbd⟩ := Kmain_cont_bound D ε
  obtain ⟨Cf, Yf, hCf, hf⟩ := thetaAbs_far D ε
  refine ⟨fun _ => 0, D.Kmain ε, max (max Cn CK) Cf, c, max Yn Yf, le_max_of_le_left (le_max_of_le_left hCn),
    hc, continuous_const, hK, ?_, ?_, ?_, ?_⟩
  · intro τ hτ; simpa using by positivity
  · intro τ hτ
    exact (hKbd τ hτ).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right _ _)) (by positivity))
  · intro z hz τ hτ hle
    refine (hn z ((le_max_left _ _).trans hz) τ hτ hle).trans ?_
    gcongr
    exact le_max_of_le_left (le_max_left _ _)
  · intro z hz τ hτ hlt
    refine (hf z ((le_max_right _ _).trans hz) τ hτ hlt).trans ?_
    gcongr
    exact le_max_right _ _

/-! ### Part II: geometry (rational conjugation of a rectangular coset) -/

/-- Normalised rectangular theta kernel of parity `ε` at the coset `s`. -/
def rectNorm (M N : ℕ) [NeZero M] [NeZero N] (ε : Bool) (s : TernaryThetaRectangularDiscriminant.Residues M N)
    (z τ : ℍ) : ℂ :=
  match ε with
  | false => TernaryThetaRectangularEvenKernel.normalized M N s z τ
  | true => TernaryThetaRectangularVectorKernel.normalized M N s z τ

/-- **(II)** For `σ ∈ SL₂(ℤ)` the kernel at the cusp `σ∞` is a `CuspParam` sum: with
`P n = conj(σ⁻¹)(dilate(point M N s n))`,
`rectNorm ε s (halfSource (σ • z)) τ = nrm ε τ · Σ_n test z τ (P n)` (by `test_dilate`, `test_invariant`),
and `P` is a `CuspParam`: the lattice `conj σ⁻¹ ∘ dilate (rectangular lattice)` is rational, hence contains a
multiple `m e` of the isotropic vector `e = (0,1,0)`; completing the corresponding primitive vector of `ℤ³` to a
basis gives `P n = p0 + n₀ f₁ + n₁ f₂ + n₂ m e`, injectivity of `(n₀,n₁) ↦ (P₀,P₂)` from `det ≠ 0`, and `δ`
from rationality of `P₂`. -/
theorem rectNorm_eq (M N : ℕ) [NeZero M] [NeZero N] (ε : Bool)
    (s : TernaryThetaRectangularDiscriminant.Residues M N) (z τ : ℍ) :
    rectNorm M N ε s z τ = (nrm ε τ : ℂ) *
      ∑' m : Fin 3 → ℤ, testFn ε z τ (TernaryThetaRectangularVectorKernel.point M N s m) := by
  cases ε <;> rfl

theorem gaussian_conj_smul (g : SL(2,ℝ)) (z τ : ℍ) (w : Fin 3 → ℝ) :
    TernaryThetaSchwartz.gaussian (g • z) τ (TernaryTraceZero.conjugate g w) =
      TernaryThetaSchwartz.gaussian z τ w := by
  simp only [TernaryThetaSchwartz.gaussian_apply, TernaryThetaPartialDerivatives.scalarTerm,
    TernaryThetaPartialDerivatives.uFactor, TernaryThetaPartialDerivatives.vFactor, TernaryTraceZero.quadratic_conjugate,
    TernaryThetaMajorant.invariant]

theorem testFn_conj_smul (ε : Bool) (g : SL(2,ℝ)) (z τ : ℍ) (w : Fin 3 → ℝ) :
    testFn ε (g • z) τ (TernaryTraceZero.conjugate g w) = testFn ε z τ w := by
  cases ε
  · exact gaussian_conj_smul g z τ w
  · exact TernaryThetaOddSchwartz.test_invariant g z τ w

theorem testFn_half (ε : Bool) (σ : SL(2,ℤ)) (z τ : ℍ) (w : Fin 3 → ℝ) :
    testFn ε (TernaryThetaSelectedDilation.halfSource (σ • z)) τ w =
      testFn ε z τ (TernaryTraceZero.conjugate (TernaryThetaInvariant.realMatrix σ⁻¹)
        (TernaryThetaSelectedDilation.dilateVector w)) := by
  have h1 : testFn ε (TernaryThetaSelectedDilation.halfSource (σ • z)) τ w =
      testFn ε (σ • z) τ (TernaryThetaSelectedDilation.dilateVector w) := by
    cases ε
    · exact (TernaryThetaSelectedDilation.gaussian_dilate _ _ _).symm
    · exact (TernaryThetaSelectedDilation.test_dilate _ _ _).symm
  rw [h1]
  have h2 := testFn_conj_smul ε (TernaryThetaInvariant.realMatrix σ⁻¹) (σ • z) τ
    (TernaryThetaSelectedDilation.dilateVector w)
  rw [TernaryThetaInvariant.realMatrix_smul, inv_smul_smul] at h2
  exact h2.symm

/-- **(II)** For `σ ∈ SL₂(ℤ)` the kernel at the cusp `σ∞` is a `CuspParam` sum: with
`P n = conj(σ⁻¹)(dilate(point M N s n))`,
`rectNorm ε s (halfSource (σ • z)) τ = nrm ε τ · Σ_n test z τ (P n)` (by `test_dilate`, `test_invariant`),
and `P` is a `CuspParam`: the lattice `conj σ⁻¹ ∘ dilate (rectangular lattice)` is rational, hence contains a
multiple `m e` of the isotropic vector `e = (0,1,0)`; completing the corresponding primitive vector of `ℤ³` to a
basis gives `P n = p0 + n₀ f₁ + n₁ f₂ + n₂ m e`, injectivity of `(n₀,n₁) ↦ (P₀,P₂)` from `det ≠ 0`, and `δ`
from rationality of `P₂`. (Algebra: `CuspLattice.exists_param`, `CuspLattice.exists_discrete`;
geometry: `CuspGeom.exists_affine`.) -/
theorem exists_cuspParam (M N : ℕ) [NeZero M] [NeZero N] (ε : Bool)
    (s : TernaryThetaRectangularDiscriminant.Residues M N) (σ : SL(2,ℤ)) :
    ∃ D : CuspParam, ∀ z τ : ℍ, rectNorm M N ε s (TernaryThetaSelectedDilation.halfSource (σ • z)) τ =
      D.thetaAbs ε z τ := by
  obtain ⟨c, A, hA, hP⟩ := CuspGeom.exists_affine M N s σ
  obtain ⟨f1, f2, m, F, hm, hdet, hF⟩ := CuspLattice.exists_param A hA
  obtain ⟨δ, hδ, hdisc⟩ := CuspLattice.exists_discrete (f1 2) (f2 2) (c 2)
  let D : CuspParam :=
    { p0 := fun i => (c i : ℝ), f1 := fun i => (f1 i : ℝ), f2 := fun i => (f2 i : ℝ), m := (m : ℝ)
      m_pos := by exact_mod_cast hm
      det_ne := by
        have : ((f1 0 * f2 2 - f1 2 * f2 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hdet
        simpa using this
      disc := ⟨(δ : ℝ), by exact_mod_cast hδ, fun n => by
        have h := hdisc (n 0) (n 1)
        have e : (c 2 : ℝ) + (n 0 : ℝ) * f1 2 + (n 1 : ℝ) * f2 2 =
            ((c 2 + (n 0 : ℚ) * f1 2 + (n 1 : ℚ) * f2 2 : ℚ) : ℝ) := by push_cast; ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [e]
        rcases h with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h⟩ }
  have hpt : ∀ n, D.pt n = TernaryTraceZero.conjugate (TernaryThetaInvariant.realMatrix σ⁻¹)
      (TernaryThetaSelectedDilation.dilateVector
        (TernaryThetaRectangularVectorKernel.point M N s (F n))) := by
    intro n
    rw [hP, hF]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [CuspParam.pt, D, CuspLattice.e1] <;> ring
  refine ⟨D, fun z τ => ?_⟩
  rw [rectNorm_eq, CuspParam.thetaAbs]
  congr 1
  rw [← F.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [testFn_half, hpt]

/-! ### Part III: projection -/

theorem kernelB_hasSplit {q : ℕ} [NeZero q] (b : Bool) (r : VecIndex q) (σ : SL(2,ℤ)) :
    HasSplit (fun z τ => kernelB b r (σ • z) τ) := by
  classical
  have key : ∀ z τ : ℍ, kernelB b r (σ • z) τ =
      ∑ h : TernaryThetaAffineSourceSpace.image (q*q),
        ((Fintype.card (TernaryThetaAffineSourceSpace.image (q*q)) : ℂ)⁻¹) *
          rectNorm (TernaryThetaAffineCoordinates.width (q*q)) (TernaryThetaAffineCoordinates.period (q*q))
            b (h.val r) (TernaryThetaSelectedDilation.halfSource (σ • z)) τ := by
    intro z τ
    cases b <;>
    · simp only [kernelB, rectNorm, TernaryThetaAffineProjectedKernels.even,
        TernaryThetaAffineProjectedKernels.odd, TernaryThetaAffineSourceSpace.project,
        FinitePermutationProjector.linear, FinitePermutationProjector.project]
      unfold FinitePermutationProjector.project
      exact Finset.mul_sum _ _ _
  refine HasSplit.congr (HasSplit.sum Finset.univ fun h _ => ?_) fun z τ => (key z τ).symm
  obtain ⟨D, hD⟩ := exists_cuspParam (TernaryThetaAffineCoordinates.width (q*q))
    (TernaryThetaAffineCoordinates.period (q*q)) b (h.val r) σ
  exact (D.hasSplit b).smul _ |>.congr fun z τ => by rw [hD]

end CuspSplit
end DirichletWeylBound.POS
