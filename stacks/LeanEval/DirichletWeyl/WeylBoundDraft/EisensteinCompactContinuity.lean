module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ComplexWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinCompactContinuity
open Complex MeasureTheory Set EisensteinAFE

/-- Actual paired GL2 weights are continuous in the real spectral parameter. -/
lemma continuous_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    {y : ℝ} (hy : 0<y) : Continuous (fun t : ℝ => GL2AFEWeight.weight χ j t y) := by
  have he : (fun t : ℝ => GL2AFEWeight.weight χ j t y)=
      fun t : ℝ => GL2ComplexWeight.weight χ j (t:ℂ) y := by
    funext t
    exact (GL2ComplexWeight.weight_real χ j t y).symm
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : (t:ℂ)∈GL2ComplexWeight.strip := by simp [GL2ComplexWeight.strip]
  exact ((GL2ComplexWeight.differentiableOn_weight χ j hj hy).continuousOn.continuousAt
    (GL2ComplexWeight.isOpen_strip.mem_nhds ht)).comp continuous_ofReal.continuousAt

/-- The actual finite divisor formula gives spectral continuity of every Hecke coefficient. -/
lemma continuous_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Continuous (fun t : ℝ => EisensteinHecke.coefficient q χ t n) := by
  simp_rw [EisensteinHecke.coefficient_def]
  apply continuous_finsetSum
  intro p hp
  have h1 : (p.1:ℂ)≠0 := by exact_mod_cast
    (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).ne'
  have h2 : (p.2:ℂ)≠0 := by exact_mod_cast
    (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
  exact (continuous_const.mul ((continuous_const.mul continuous_ofReal).const_cpow (Or.inl h1))).mul
    ((continuous_const.mul continuous_ofReal).const_cpow (Or.inl h2))

lemma continuous_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ+) :
    Continuous (fun t : ℝ => oneTerm χ t n) :=
  ((continuous_coefficient χ n.val).div_const _).mul
    (continuous_weight χ 1 (by norm_num) (div_pos (by exact_mod_cast n.pos) (by exact_mod_cast NeZero.pos q)))

lemma continuous_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : HeckeSquare.TripleIndex q) :
    Continuous (fun t : ℝ => squareTerm χ t p) :=
  ((continuous_coefficient χ _).div_const _).mul
    (continuous_weight χ 2 (by norm_num) (div_pos (by exact_mod_cast (squareFrequency p).pos)
      (sq_pos_of_pos (by exact_mod_cast NeZero.pos q))))

/-- Continuity of the literal full four-index cubic term. -/
lemma continuous_cubic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (p : CubicIndex q) :
    Continuous (fun t : ℝ => cubicTerm χ t p) :=
  (continuous_one χ p.2.1).mul (continuous_square χ (p.1,p.2.2.1,p.2.2.2))

end DirichletWeylBound.EisensteinCompactContinuity
