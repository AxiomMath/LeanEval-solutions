module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickePoincareUpperSupport
open Complex UpperHalfPlane PoincareSeries KloostermanCosets CongruenceSubgroup
variable {q : ℕ} [NeZero q]

/-- Every transformed original row has a nonzero integral bottom-right entry at q!=1. -/
lemma height_le (hq : q≠1) (g : Gamma0 q) (z : UpperHalfPlane) :
    (g.val • (FrickeMatrix.W q • z)).im ≤ 1/((q:ℝ)*z.im) := by
  let c : ℤ := -(g.val 1 0/(q:ℤ))
  let d : ℤ := g.val 1 1
  have hc : g.val 1 0= -((q:ℤ)*c) := by
    dsimp [c]
    rw [mul_neg,neg_neg,mul_comm,Int.ediv_mul_cancel (bottom_row_level g)]
  have hd : d≠0 := FrickeEisensteinRows.bottom_right_ne_zero hq g
  have hdR : 1≤|(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have hd2 : 1≤(d:ℝ)^2 := by nlinarith [sq_abs (d:ℝ)]
  have he : Complex.normSq ((d:ℂ)*z+(c:ℂ)) =
      ((d:ℝ)*z.im)^2+((d:ℝ)*z.re+(c:ℝ))^2 := by
    simp [Complex.normSq]
    ring
  have hb : z.im^2≤Complex.normSq ((d:ℂ)*z+(c:ℂ)) := by
    rw [he]
    nlinarith [sq_nonneg ((d:ℝ)*z.re+(c:ℝ)),mul_le_mul_of_nonneg_right hd2 (sq_nonneg z.im)]
  have hn : 0<Complex.normSq ((d:ℂ)*z+(c:ℂ)) := lt_of_lt_of_le (sq_pos_of_pos z.im_pos) hb
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [FrickeEisensteinGeometry.height g c d hc rfl]
  apply (div_le_div_iff₀ (mul_pos hqR hn) (mul_pos hqR z.im_pos)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hb hqR.le]

/-- Literal Wq(Pn) has an explicit positive upper-height cutoff, independently of any channel model. -/
theorem series_eq_zero (hq : q≠1) (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Set.Icc a b)
    (z : UpperHalfPlane) (hz : 1/((q:ℝ)*a)<z.im) :
    series χ n φ (FrickeMatrix.W q • z)=0 := by
  change (∑' u, term χ n φ u (FrickeMatrix.W q • z))=0
  rw [tsum_congr (g:=fun _ => (0:ℂ)) ?_,tsum_zero]
  intro u
  let g := canonicalRepresentative u
  have hf : φ (g.val • (FrickeMatrix.W q • z)).im=0 := by
    by_contra hf
    have hseed := hs hf
    have hh := height_le hq g z
    have hqR : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
    have ha' : 1/((q:ℝ)*z.im)<a := by
      apply (div_lt_iff₀ (mul_pos hqR z.im_pos)).mpr
      have hh := (div_lt_iff₀ (mul_pos hqR ha)).mp hz
      nlinarith
    linarith [hseed.1]
  rw [←(canonicalRepresentative_spec u).1,term_coset,PoincareSeries.matrixTerm,seed,hf,mul_zero,mul_zero]

end DirichletWeylBound.FrickePoincareUpperSupport
