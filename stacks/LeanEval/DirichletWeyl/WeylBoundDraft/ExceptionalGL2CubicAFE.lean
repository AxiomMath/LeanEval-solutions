module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGL2AFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex

namespace DirichletWeylBound.ExceptionalGL2AFE

def cubicTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (A : ℕ → ℂ)
    (p : EisensteinAFE.CubicIndex q) : ℂ :=
  oneTerm χ ν A p.2.1 * squareTerm χ ν A (p.1,p.2.2.1,p.2.2.2)

lemma summable_cubicTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (cubicTerm χ ν A) := by
  have hp : Summable (fun p : ℕ+ × HeckeSquare.TripleIndex q =>
      oneTerm χ ν A p.1 * squareTerm χ ν A p.2) :=
    summable_mul_of_summable_norm (summable_oneTerm χ ν hν A hA).norm (summable_squareTerm χ ν hν A hk hA).norm
  have he := (EisensteinAFE.cubicEquiv q).summable_iff.mpr hp
  exact he

lemma cubicTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (A : ℕ → ℂ)
    (p : EisensteinAFE.CubicIndex q) :
    cubicTerm χ ν A p = A p.2.1.val * A (p.2.2.1.val*p.2.2.2.val) /
      ((p.1.val.val : ℂ)*(Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) : ℂ)) *
      ExceptionalAFEWeight.weight χ 1 ν (p.2.1.val/q) * ExceptionalAFEWeight.weight χ 2 ν
        (((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  rw [cubicTerm,oneTerm,weightedTerm,squareTerm_eq]
  have hs : Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) =
      Real.sqrt (p.2.1.val : ℝ)*Real.sqrt ((p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) := by
    rw [Nat.mul_assoc,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  rw [hs,ofReal_mul]
  simp only [EisensteinAFE.squareFrequency,PNat.mk_coe]
  ring

lemma summable_norm_cubicTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (A : ℕ → ℂ) {C k : ℝ} (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k) :
    Summable (fun p : EisensteinAFE.CubicIndex q => ‖cubicTerm χ ν A p‖) :=
  (summable_cubicTerm χ ν hν A hk hA).norm

section Analytic
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
  (L Λ : ℂ → ℂ) (A : ℕ → ℂ) (hHecke : HeckeSquare.HeckeRelation q A) {C k r : ℝ}
  (hk : 0 ≤ k) (hA : ∀ n : ℕ, 0 < n → ‖A n‖ ≤ C*(n : ℝ)^k)
  (hDir : ∀ s : ℂ, r < s.re → L s = LSeries A s)
  (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (hL : Differentiable ℂ Λ)
  (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
  (hG : VerticalExponentialGrowth Λ)

include hν hHecke hk hA hDir hcomp hL hFE hG

omit hHecke hk in
lemma central_eq_one_series :
    L (1/2) = 2*∑' n : ℕ+, A n.val/(Real.sqrt (n.val : ℝ) : ℂ)*ExceptionalAFEWeight.weight χ 1 ν (n.val/q) := by
  have h := (hasSum_oneTerm χ ν hν L Λ A hA hDir hcomp hL hFE hG).tsum_eq
  change (∑' n : ℕ+, A n.val/(Real.sqrt (n.val : ℝ) : ℂ)*ExceptionalAFEWeight.weight χ 1 ν (n.val/q)) = _ at h
  rw [h]
  ring

lemma square_eq_three_series :
    L (1/2)^2 = 2*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
      A (n2.val*n3.val)/((d.val.val : ℂ)*(Real.sqrt ((n2.val*n3.val : ℕ) : ℝ) : ℂ))*
        ExceptionalAFEWeight.weight χ 2 ν (((d.val.val^2*n2.val*n3.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  have hs := summable_squareTerm χ ν hν A hk hA
  have h := (hasSum_squareTerm χ ν hν L Λ A hHecke hk hA hDir hcomp hL hFE hG).tsum_eq
  rw [hs.tsum_prod] at h
  simp_rw [(hs.prod_factor _).tsum_prod,squareTerm_eq] at h
  change (∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
    A (n2.val*n3.val)/((d.val.val : ℂ)*(Real.sqrt ((n2.val*n3.val : ℕ) : ℝ) : ℂ))*
      ExceptionalAFEWeight.weight χ 2 ν (((d.val.val^2*n2.val*n3.val : ℕ) : ℝ)/(q : ℝ)^2)) = _ at h
  rw [h]
  ring

lemma tsum_cubicTerm :
    (∑' p : EisensteinAFE.CubicIndex q, cubicTerm χ ν A p) = L (1/2)^3/4 := by
  have he := (EisensteinAFE.cubicEquiv q).tsum_eq (fun p : ℕ+ × HeckeSquare.TripleIndex q =>
    oneTerm χ ν A p.1 * squareTerm χ ν A p.2)
  change (∑' p : EisensteinAFE.CubicIndex q, cubicTerm χ ν A p) = _ at he
  rw [he,← tsum_mul_tsum_of_summable_norm (summable_oneTerm χ ν hν A hA).norm
    (summable_squareTerm χ ν hν A hk hA).norm,(hasSum_oneTerm χ ν hν L Λ A hA hDir hcomp hL hFE hG).tsum_eq,
    (hasSum_squareTerm χ ν hν L Λ A hHecke hk hA hDir hcomp hL hFE hG).tsum_eq]
  ring

/-- The exact real-order scalar GL2 cubic AFE, with explicit analytic and Hecke inputs and original weights. -/
lemma cubic_eq_four_series :
    L (1/2)^3 = 4*∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
      A n1.val * A (n2.val*n3.val)/
        ((d.val.val : ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val : ℕ) : ℝ) : ℂ))*
      ExceptionalAFEWeight.weight χ 1 ν (n1.val/q)*
      ExceptionalAFEWeight.weight χ 2 ν (((d.val.val^2*n2.val*n3.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  have hs := summable_cubicTerm χ ν hν A hk hA
  have h := tsum_cubicTerm χ ν hν L Λ A hHecke hk hA hDir hcomp hL hFE hG
  rw [hs.tsum_prod] at h
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod,cubicTerm_eq] at h
  rw [h]
  ring

end Analytic

end DirichletWeylBound.ExceptionalGL2AFE
