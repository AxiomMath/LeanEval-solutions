module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGL2Kernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGL2MellinSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.GeneralGL2Dirichlet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped Topology

namespace DirichletWeylBound.ExceptionalGL2AFE

lemma hasSum_power_piece {ι : Type*} [Countable ι] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2) (L Λ : ℂ → ℂ)
    (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (hL : Differentiable ℂ Λ)
    (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
    (hG : VerticalExponentialGrowth Λ) (j : ℕ) (hj : 1 ≤ j)
    {c : ℝ} (hc : 0 < c) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i/((N i).val : ℂ)^(1/2+(c : ℂ))))
    (hseries : ∀ v : ℝ, (∑' i, a i/((N i).val : ℂ)^(1/2+AFEWeight.line c v)) = L (1/2+AFEWeight.line c v)^j) :
    HasSum (fun i => weightedTerm χ j ν ((q : ℝ)^j) (a i) (N i)) (L (1/2)^j/2) := by
  have hQ : 0 < (q : ℝ)^j := pow_pos (by exact_mod_cast NeZero.pos q) _
  have h := hasSum_weightedTerm χ j hj ν hν hc hQ a N hs
  simp only [mellinTerm,tsum_mul_right,hseries] at h
  have hk (v : ℝ) := kernel_right χ ν hν L Λ hcomp j (AFEWeight.line c v) (by simp only [AFEWeight.line,add_re,div_ofNat_re,one_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]; linarith)
  simp_rw [← hk] at h
  convert h using 1
  have he := power_eq_line_integral χ ν hν L Λ hcomp hL hFE hG j hj c hc
  rw [he]
  change _ = (((2*Real.pi)⁻¹ : ℝ) : ℂ) * VerticalContour.verticalIntegral (fun z => kernel χ ν Λ j z/z) c
  push_cast
  ring

def oneTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (A : ℕ → ℂ) (n : ℕ+) : ℂ :=
  weightedTerm χ 1 ν q (A n.val) n

def squareTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (A : ℕ → ℂ)
    (p : HeckeSquare.TripleIndex q) : ℂ :=
  weightedTerm χ 2 ν ((q : ℝ)^2) (A (p.2.1.val*p.2.2.val)) (EisensteinAFE.squareFrequency p)

lemma summable_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (oneTerm χ ν A) := by
  have hc : (0 : ℝ) < |k|+2 := by positivity
  have hck : k+1 < 1/2+(|k|+2) := by linarith [le_abs_self k]
  exact (hasSum_weightedTerm χ 1 (by norm_num) ν hν hc (by exact_mod_cast NeZero.pos q)
    (fun n : ℕ+ => A n.val) id (GeneralGL2AFE.summable_positive_coefficient hA (by simpa using hck))).summable

lemma summable_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (squareTerm χ ν A) := by
  have hc : (0 : ℝ) < |k|+2 := by positivity
  have hck : k+1 < 1/2+(|k|+2) := by linarith [le_abs_self k]
  exact (hasSum_weightedTerm χ 2 (by norm_num) ν hν hc (sq_pos_of_pos (by exact_mod_cast NeZero.pos q))
    (fun p : HeckeSquare.TripleIndex q => A (p.2.1.val*p.2.2.val)) EisensteinAFE.squareFrequency
    (HeckeSquare.summable_tripleTerm hk hA (by simpa using hck))).summable

lemma hasSum_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (L Λ : ℂ → ℂ) (A : ℕ → ℂ) {C k r : ℝ}
    (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    (hDir : ∀ s : ℂ, r < s.re → L s = LSeries A s)
    (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (hL : Differentiable ℂ Λ)
    (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
    (hG : VerticalExponentialGrowth Λ) :
    HasSum (oneTerm χ ν A) (L (1/2)/2) := by
  let c : ℝ := |r|+|k|+2
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : k+1 < 1/2+c := by dsimp [c]; linarith [le_abs_self k,abs_nonneg r]
  have hcr : r < 1/2+c := by dsimp [c]; linarith [le_abs_self r,abs_nonneg k]
  have h := hasSum_power_piece χ ν hν L Λ hcomp hL hFE hG 1 (by norm_num) hc
    (fun n : ℕ+ => A n.val) id
    (GeneralGL2AFE.summable_positive_coefficient hA (by simpa using hck)) (fun v => by
      rw [pow_one,hDir _ (by simpa [AFEWeight.line] using hcr),GeneralGL2AFE.LSeries_eq_positive]
      rfl)
  change HasSum (fun n : ℕ+ => weightedTerm χ 1 ν q (A n.val) n) _
  simpa only [pow_one,id_eq] using h

lemma hasSum_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (L Λ : ℂ → ℂ) (A : ℕ → ℂ) (hHecke : HeckeSquare.HeckeRelation q A) {C k r : ℝ}
    (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
    (hDir : ∀ s : ℂ, r < s.re → L s = LSeries A s)
    (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (hL : Differentiable ℂ Λ)
    (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
    (hG : VerticalExponentialGrowth Λ) :
    HasSum (squareTerm χ ν A) (L (1/2)^2/2) := by
  let c : ℝ := |r|+|k|+2
  have hc : 0 < c := by dsimp [c]; positivity
  have hck : k+1 < 1/2+c := by dsimp [c]; linarith [le_abs_self k,abs_nonneg r]
  have hcr : r < 1/2+c := by dsimp [c]; linarith [le_abs_self r,abs_nonneg k]
  apply hasSum_power_piece χ ν hν L Λ hcomp hL hFE hG 2 (by norm_num) hc
  · exact HeckeSquare.summable_tripleTerm hk hA (by simpa using hck)
  · intro v
    rw [hDir _ (by simpa [AFEWeight.line] using hcr)]
    exact GeneralGL2AFE.tsum_square_coefficient hHecke hk hA (by simpa [AFEWeight.line] using hck)

lemma squareTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (A : ℕ → ℂ)
    (p : HeckeSquare.TripleIndex q) :
    squareTerm χ ν A p = A (p.2.1.val*p.2.2.val) /
      ((p.1.val.val : ℂ)*(Real.sqrt ((p.2.1.val*p.2.2.val : ℕ) : ℝ) : ℂ)) *
      ExceptionalAFEWeight.weight χ 2 ν (((EisensteinAFE.squareFrequency p).val : ℝ)/(q : ℝ)^2) := by
  simp only [squareTerm,weightedTerm,EisensteinAFE.sqrt_squareFrequency,ofReal_mul,ofReal_natCast]

lemma summable_norm_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (fun n : ℕ+ => ‖oneTerm χ ν A n‖) := (summable_oneTerm χ ν hν A hA).norm

lemma summable_norm_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (fun p : HeckeSquare.TripleIndex q => ‖squareTerm χ ν A p‖) := (summable_squareTerm χ ν hν A hk hA).norm

end DirichletWeylBound.ExceptionalGL2AFE
