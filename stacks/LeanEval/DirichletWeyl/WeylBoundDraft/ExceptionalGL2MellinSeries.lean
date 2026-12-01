module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GeneralGL2MellinSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalAFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped Topology

namespace DirichletWeylBound.ExceptionalGL2AFE

/-- The real-order weighted coefficient at a genuine positive integer frequency. -/
def weightedTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν Q : ℝ)
    (a : ℂ) (N : ℕ+) : ℂ :=
  a/(Real.sqrt (N.val:ℝ):ℂ)*ExceptionalAFEWeight.weight χ j ν (N.val/Q)

/-- An indexed Mellin term, with a positive integer frequency. -/
def mellinTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν Q c : ℝ)
    (a : ℂ) (N : ℕ+) (v : ℝ) : ℂ :=
  a / (N.val : ℂ) ^ (1 / 2 + AFEWeight.line c v) *
    ExceptionalAFEWeight.integrand χ j ν (1 / Q) (AFEWeight.line c v)

theorem mellinTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν c : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) (v : ℝ) :
    mellinTerm χ j ν Q c a N v = a / (Real.sqrt (N.val : ℝ) : ℂ) *
      ExceptionalAFEWeight.integrand χ j ν (N.val / Q) (AFEWeight.line c v) := by
  have hn : (N.val : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hp : (N.val : ℂ) ^ (-AFEWeight.line c v) *
      (((1 / Q : ℝ) : ℂ) ^ (-AFEWeight.line c v)) =
      (((N.val / Q : ℝ) : ℂ) ^ (-AFEWeight.line c v)) := by
    rw [← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hQ.le),
      ← ofReal_mul]
    congr 2
    ring
  rw [mellinTerm,Complex.cpow_add _ _ hn,EisensteinAFE.nat_half_cpow,div_mul_eq_div_mul_one_div,
    one_div, ← Complex.cpow_neg]
  unfold ExceptionalAFEWeight.integrand
  calc
    _ = a / (Real.sqrt (N.val : ℝ) : ℂ) *
      ((N.val : ℂ) ^ (-AFEWeight.line c v) *
        (((1 / Q : ℝ) : ℂ) ^ (-AFEWeight.line c v))) *
      ExceptionalAFEWeight.pairRatio χ ν (AFEWeight.line c v) ^ j *
      exp (((2*j : ℕ) : ℂ) * AFEWeight.line c v ^ 2) / AFEWeight.line c v := by ring
    _ = _ := by rw [hp]; ring

theorem integrable_mellinTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (hj : 1 ≤ j) (ν : ℝ) (hν : |ν|<1/2) {c : ℝ} (hc : 0 < c) {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) :
    Integrable (mellinTerm χ j ν Q c a N) := by
  change Integrable (fun v => mellinTerm χ j ν Q c a N v)
  simp_rw [mellinTerm_eq χ j ν c hQ]
  exact (ExceptionalAFEWeight.integrable_line χ j hj ν hν
    (div_pos (by exact_mod_cast N.pos) hQ) hc).const_mul _

theorem weightedTerm_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (hj : 1 ≤ j) (ν : ℝ) (hν : |ν|<1/2) {c : ℝ} (hc : 0 < c) {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) :
    weightedTerm χ j ν Q a N = (((2*Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ v : ℝ, mellinTerm χ j ν Q c a N v := by
  simp_rw [mellinTerm_eq χ j ν c hQ]
  rw [integral_const_mul,weightedTerm,
    ExceptionalAFEWeight.weight_eq_line χ j hj ν hν (div_pos (by exact_mod_cast N.pos) hQ) hc,
    VerticalContour.verticalIntegral]
  simp only [AFEWeight.line]
  ring

/-- The imaginary part of the exponent does not change the absolute Dirichlet coefficient. -/
theorem norm_line_coefficient (a : ℂ) (N : ℕ+) (c v : ℝ) :
    ‖a / (N.val : ℂ) ^ (1/2 + AFEWeight.line c v)‖ =
      ‖a / (N.val : ℂ) ^ (1/2+(c : ℂ))‖ := by
  simp only [norm_div,Complex.norm_natCast_cpow_of_pos N.pos]
  norm_num [AFEWeight.line]

/-- The absolute integrals are summable, using genuine half-plane coefficient summability. -/
theorem summable_integral_norm {ι : Type*} [Countable ι] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (ν : ℝ) (hν : |ν|<1/2) {c : ℝ} (hc : 0 < c)
    {Q : ℝ} (hQ : 0 < Q) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i / ((N i).val : ℂ) ^ (1/2+(c : ℂ)))) :
    Summable (fun i => ∫ v : ℝ, ‖mellinTerm χ j ν Q c (a i) (N i) v‖) := by
  obtain ⟨A,hA,hbound⟩ := ExceptionalAFEWeight.exists_strip_majorant χ j hj ν hν
    (one_div_pos.mpr hQ) hc (le_refl c)
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun v => norm_nonneg _))
    (f := fun i => ‖a i / ((N i).val : ℂ) ^ (1/2+(c : ℂ))‖ * A *
      ∫ v : ℝ, GL2AFEWeight.envelope j 0 v)
  · intro i
    rw [← integral_const_mul]
    apply integral_mono (integrable_mellinTerm χ j hj ν hν hc hQ (a i) (N i)).norm
      ((GL2AFEWeight.integrable_envelope j 0 hj).const_mul _)
    intro v
    dsimp only
    rw [mellinTerm,norm_mul,norm_line_coefficient]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (hbound c ⟨le_rfl,le_rfl⟩ v) (norm_nonneg _)
  · exact (hs.norm.mul_right A).mul_right _

/-- A reusable, fully justified sum-integral interchange for the actual GL2 weights. -/
theorem hasSum_weightedTerm {ι : Type*} [Countable ι] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (ν : ℝ) (hν : |ν|<1/2) {c : ℝ} (hc : 0 < c)
    {Q : ℝ} (hQ : 0 < Q) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i / ((N i).val : ℂ) ^ (1/2+(c : ℂ)))) :
    HasSum (fun i => weightedTerm χ j ν Q (a i) (N i))
      ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, ∑' i, mellinTerm χ j ν Q c (a i) (N i) v) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (fun i => integrable_mellinTerm χ j hj ν hν hc hQ (a i) (N i))
    (summable_integral_norm χ j hj ν hν hc hQ a N hs)).mul_left (((2*Real.pi)⁻¹ : ℝ) : ℂ)
  simpa only [← weightedTerm_eq_integral χ j hj ν hν hc hQ] using h

end DirichletWeylBound.ExceptionalGL2AFE
