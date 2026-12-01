module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PoincareUpperSupport
open Complex UpperHalfPlane PoincareSeries KloostermanCosets CongruenceSubgroup

/-- A canonical nonzero integral lower-left entry forces the usual reciprocal-height bound. -/
lemma im_le_inv (g : SL2) (z : UpperHalfPlane) (hc : 1 ≤ g 1 0) : (g • z).im ≤ 1/z.im := by
  have hcR : 1 ≤ (g 1 0 : ℝ) := by exact_mod_cast hc
  have hsq : z.im^2 ≤ Complex.normSq (denominator g z) := by
    rw [normSq_denominator]
    nlinarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)), z.im_pos,
      mul_le_mul_of_nonneg_right hcR z.im_pos.le]
  rw [PoincareSeries.im_smul]
  apply (div_le_iff₀ (Complex.normSq_pos.mpr (denominator_ne_zero g z))).mpr
  have h := (le_div_iff₀ z.im_pos).mpr (by simpa only [pow_two] using hsq)
  simpa only [one_div_mul_eq_div] using h

/-- Literal compact-height Poincare series have an explicit upper support bound at infinity. -/
theorem series_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b)
    (z : UpperHalfPlane) (hz : max b (1/a) < z.im) : series χ n φ z = 0 := by
  change (∑' u, term χ n φ u z) = 0
  rw [tsum_congr (g := fun _ => (0:ℂ)) ?_, tsum_zero]
  intro u
  let g := canonicalRepresentative u
  have hcan := (canonicalRepresentative_spec u).2
  have hf : φ (g.val • z).im = 0 := by
    by_contra hn
    have hp := hs hn
    rcases hcan with hc | ⟨hc,hd⟩
    · have hb := im_le_inv g.val z (by dsimp [g]; omega)
      have hi : 1/z.im < a := (div_lt_iff₀ z.im_pos).mpr (by
        have hi := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hz)
        nlinarith)
      linarith [hp.1]
    · have he : (g.val • z).im = z.im := by
        rw [PoincareSeries.im_smul, normSq_denominator]
        change (canonicalRepresentative u).val 1 0 = 0 at hc
        change (canonicalRepresentative u).val 1 1 = 1 at hd
        simp [g,hc,hd]
      rw [he] at hp
      exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hz)) hp.2
  rw [← (canonicalRepresentative_spec u).1, term_coset, PoincareSeries.matrixTerm, seed, hf, mul_zero, mul_zero]

end DirichletWeylBound.PoincareUpperSupport
