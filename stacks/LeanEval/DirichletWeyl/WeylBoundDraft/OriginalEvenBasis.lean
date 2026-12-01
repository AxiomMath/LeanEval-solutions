module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenHilbert
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenBasis
open Complex CompactQuotientL2 OriginalReflectionParity OriginalPoincareParseval
open OriginalCubicSpectralBasis
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (b : Basis χ)

lemma coefficient_even (F : DomainL2 q) (i : b.ι) (hi : b.parity i = 1) :
    coefficient χ b.e (evenPart χ F) i = coefficient χ b.e F i := by
  apply OriginalEvenHilbert.inner_even_of_even χ
  simpa only [hi, Complex.ofReal_one, one_smul] using b.reflection i

lemma coefficient_odd (F : DomainL2 q) (i : b.ι) (hi : b.parity i = -1) :
    coefficient χ b.e (evenPart χ F) i = 0 := by
  apply OriginalEvenHilbert.inner_even_of_odd χ
  simpa only [hi, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using b.reflection i

lemma coefficient_eq (F : DomainL2 q) (i : b.ι) :
    coefficient χ b.e (evenPart χ F) i =
      if b.parity i = 1 then coefficient χ b.e F i else 0 := by
  classical
  rcases b.sign i with hi | hi
  · rw [coefficient_even b F i hi, ite_eq_left hi]
  · rw [coefficient_odd b F i hi, ite_eq_right (by rw [hi]; norm_num)]

/-- The literal squared even coefficient on the same original joint basis. -/
def term (F : DomainL2 q) (i : b.ι) : ℝ :=
  if b.parity i = 1 then ‖coefficient χ b.e F i‖^2 else 0

lemma term_eq (F : DomainL2 q) (i : b.ι) :
    term b F i = ‖coefficient χ b.e (evenPart χ F) i‖^2 := by
  classical
  rw [coefficient_eq]
  split_ifs <;> simp [term, *]

lemma term_nonneg (F : DomainL2 q) (i : b.ι) : 0 ≤ term b F i := by
  rw [term_eq]
  positivity

lemma summable (F : DomainL2 q) : Summable (term b F) := by
  have h := absolute_series χ b.e (evenPart χ F) (evenPart χ F)
  apply h.congr
  intro i
  rw [term_eq, norm_mul, norm_conj, pow_two]

lemma bessel (F : DomainL2 q) :
    (∑' i, term b F i) ≤ (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  simp_rw [term_eq]
  exact (ClosedSubspaceDiagonal.bessel (CuspidalZeroModeClosed.closedSubmodule χ) b.e
    (evenPart χ F)).trans_eq (OriginalEvenHilbert.norm_even_sq χ F)

lemma finite_bessel (F : DomainL2 q) (J : Finset b.ι) :
    (∑ i ∈ J, term b F i) ≤ (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 :=
  ((summable b F).sum_le_tsum J (fun i _ => term_nonneg b F i)).trans (bessel b F)

/-- The cutoff contains exactly the actual even ordinary and exceptional eigenvectors. -/
lemma cutoff_bessel (F : DomainL2 q) (L : ℝ) (hL : 0 ≤ L) :
    (∑ i ∈ b.evenCutoff L hL, ‖coefficient χ b.e F i‖^2) ≤
      (‖F‖^2 + (inner ℂ F (OriginalReflection.operator χ F)).re)/2 := by
  have h := finite_bessel b F (b.evenCutoff L hL)
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [term, ite_eq_left ((b.mem_evenCutoff L hL i).mp hi).2]

end DirichletWeylBound.OriginalEvenBasis
