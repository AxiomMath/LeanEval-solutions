module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTileDecayPairing
open UpperHalfPlane Complex

lemma PolynomialGrowth.const_mul {F : ℍ→ℂ} {k : ℕ} (h : PolynomialGrowth F k) (a : ℂ) :
    PolynomialGrowth (fun z => a*F z) k := by
  intro σ
  obtain ⟨C,hC,hb⟩ := h σ
  refine ⟨‖a‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro z hx hy
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hx hy) (norm_nonneg _)

lemma PolynomialGrowth.add {F G : ℍ→ℂ} {k : ℕ}
    (hF : PolynomialGrowth F k) (hG : PolynomialGrowth G k) :
    PolynomialGrowth (fun z => F z+G z) k := by
  intro σ
  obtain ⟨A,hA,hF⟩ := hF σ
  obtain ⟨B,hB,hG⟩ := hG σ
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro z hx hy
  exact (norm_add_le _ _).trans (by rw [add_mul];exact add_le_add (hF z hx hy) (hG z hx hy))

lemma PolynomialGrowth.sub {F G : ℍ→ℂ} {k : ℕ}
    (hF : PolynomialGrowth F k) (hG : PolynomialGrowth G k) :
    PolynomialGrowth (fun z => F z-G z) k := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hF.add (hG.const_mul (-1))

end DirichletWeylBound.FiniteTileDecayPairing
