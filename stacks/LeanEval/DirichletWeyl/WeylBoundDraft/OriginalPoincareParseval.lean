module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedSubspaceDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenbasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareParseval
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus PoincareDomainL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual orthogonal cusp projection inside the original quotient Hilbert space. -/
def project (χ : DirichletCharacter ℂ q) (F : DomainL2 q) : CuspidalZeroModeClosed.closedSubmodule χ :=
  ClosedSubspaceParseval.project (CuspidalZeroModeClosed.closedSubmodule χ) F

def remainder (χ : DirichletCharacter ℂ q) (F : DomainL2 q) : DomainL2 q := F-(project χ F).val

lemma remainder_mem (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    remainder χ F∈(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ :=
  ClosedSubspaceParseval.remainder_mem _ F

/-- These are coefficients against the original, embedded cuspidal eigenvectors. -/
def coefficient (χ : DirichletCharacter ℂ q) {ι : Type*}
    (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F : DomainL2 q) (i : ι) : ℂ :=
  inner ℂ (b i).val F

lemma absolute_series (χ : DirichletCharacter ℂ q) {ι : Type*}
    (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F G : DomainL2 q) :
    Summable (fun i => ‖coefficient χ b F i*conj (coefficient χ b G i)‖) :=
  ClosedSubspaceParseval.summable_coefficients _ b F G

lemma inner_identity (χ : DirichletCharacter ℂ q) {ι : Type*}
    (b : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F G : DomainL2 q) :
    inner ℂ G F=(∑'i,coefficient χ b F i*conj (coefficient χ b G i))+
      inner ℂ (remainder χ G) (remainder χ F) :=
  ClosedSubspaceParseval.gram_identity _ b F G

/-- Exact original Poincare Gram Parseval formula; the complementary remainder is retained. -/
theorem gram_identity (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    PoincareGram.gram χ n m φ ψ=
      (∑'i,coefficient χ e (value χ n φ hφ ha hφs) i*
        conj (coefficient χ e (value χ m ψ hψ hc hψs) i))+
      inner ℂ (remainder χ (value χ m ψ hψ hc hψs)) (remainder χ (value χ n φ hφ ha hφs)) := by
  rw [gram_eq_inner χ n m φ ψ hφ hψ ha hc hφs hψs]
  exact inner_identity χ e _ _

lemma remainder_nonnegative (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    (inner ℂ (remainder χ F) (remainder χ F)).im=0 ∧
      0≤(inner ℂ (remainder χ F) (remainder χ F)).re :=
  ⟨inner_self_im (𝕜:=ℂ) _,inner_self_nonneg (𝕜:=ℂ)⟩

/-- The exact diagonal remainder is its original Hilbert-space squared norm. -/
theorem diagonal_identity (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    (PoincareGram.gram χ n n φ φ).re=
      (∑'i,‖coefficient χ e (value χ n φ hφ ha hs) i‖^2)+
        ‖remainder χ (value χ n φ hφ ha hs)‖^2 := by
  rw [gram_eq_inner χ n n φ φ hφ hφ ha ha hs hs]
  have hn : (inner ℂ (value χ n φ hφ ha hs) (value χ n φ hφ ha hs)).re=
      ‖value χ n φ hφ ha hs‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [hn]
  exact ClosedSubspaceDiagonal.diagonal_identity _ e _

theorem bessel (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    (∑'i,‖coefficient χ e (value χ n φ hφ ha hs) i‖^2)≤(PoincareGram.gram χ n n φ φ).re := by
  rw [diagonal_identity χ e n φ hφ ha hs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The spectral-plus-complement expression equals the literal finite geometric Kloosterman Gram. -/
theorem spectral_geometric (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    (∑'i,coefficient χ e (value χ n φ hφ ha hφs) i*
        conj (coefficient χ e (value χ m ψ hψ hc hψs) i))+
      inner ℂ (remainder χ (value χ m ψ hψ hc hψs)) (remainder χ (value χ n φ hφ ha hφs))=
      (if n=m then ∫ y in Set.Ioi (0:ℝ),PoincareGram.diagonalKernel φ ψ y else 0)+
      ∑C∈PoincareGram.levelCutoff q a c ha hc,
        PoincareGram.gramCoefficient χ n m ((PoincareFourier.levelModulusEquiv q).symm C)*
          ∫ y in Set.Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel n m φ ψ (C.val:ℝ) y v := by
  rw [← gram_identity χ e n m φ ψ hφ hψ ha hc hφs hψs]
  exact PoincareGram.gram_finite_expansion_level_moduli χ n m φ ψ hφ hψ ha hc hφs hψs

/-- An actual original nonnegative Laplacian eigenbasis supplies every Parseval identity above. -/
theorem exists_eigenbasis (χ : DirichletCharacter ℂ q) :
    ∃(ι : Type) (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (lam : ι → ℝ),
      (∀i,0≤lam i ∧ ∃hd : (e i).val∈AutomorphicLaplacian.Domain (character χ) (norm_character χ),
        AutomorphicLaplacian.laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=
          (lam i:ℂ) • (e i).val) ∧
      ∀F G : DomainL2 q,Summable (fun i => ‖coefficient χ e F i*conj (coefficient χ e G i)‖) ∧
        inner ℂ G F=(∑'i,coefficient χ e F i*conj (coefficient χ e G i))+
          inner ℂ (remainder χ G) (remainder χ F) := by
  obtain ⟨ι,e,lam,he⟩ := OriginalCuspidalEigenbasis.exists_basis χ
  exact ⟨ι,e,lam,he,fun F G => ⟨absolute_series χ e F G,inner_identity χ e F G⟩⟩

end DirichletWeylBound.OriginalPoincareParseval
