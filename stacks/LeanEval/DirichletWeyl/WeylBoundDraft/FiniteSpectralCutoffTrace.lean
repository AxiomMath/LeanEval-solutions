module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenBilinear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteSpectralCutoffTrace
open Real Complex MeasureTheory Set CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Actual finite cusp projection product; no geometric spectral-cutoff commutation is used. -/
def cusp (B : Basis χ) (L : ℝ) (hL : 0≤L) (F G : DomainL2 q) : ℂ :=
  ∑j∈B.evenCutoff L hL,OriginalEvenBilinear.cuspProduct B F G j

/-- Exact discarded part of the absolutely convergent full even cusp product series. -/
def cuspError (B : Basis χ) (L : ℝ) (hL : 0≤L) (F G : DomainL2 q) : ℂ :=
  (∑'j,OriginalEvenBilinear.cuspProduct B F G j)-cusp B L hL F G

/-- Literal selected channel bilinear density, in the same orientation as true Parseval. -/
def density (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) (F G : DomainL2 q) (t : ℝ) : ℂ :=
  inner ℂ (OriginalFrickeChannel.standardTransform χ hχ G t)
    (OriginalFrickeChannel.standardTransform χ hχ F t)

/-- Genuine compact selected spectral contribution, with dt/(2pi). -/
def continuous (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) (A Z : ℝ) (F G : DomainL2 q) : ℂ :=
  (2*Real.pi)⁻¹ • (∫t in Icc A Z,density χ hχ F G t)

/-- Exact discarded selected spectrum; it is not silently dropped from the full geometry. -/
def continuousError (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) (A Z : ℝ) (F G : DomainL2 q) : ℂ :=
  (2*Real.pi)⁻¹ • (∫t:ℝ,density χ hχ F G t)-continuous χ hχ A Z F G

lemma integrable_density (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) (F G : DomainL2 q) :
    Integrable (density χ hχ F G) := OriginalFrickeChannel.integrable_inner χ hχ G F

/-- Finite cusp plus compact channel localization retains both actual truncation errors and residual. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ) (F G : DomainL2 q) :
    (inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2=
      cusp B L hL F G+continuous χ hχ A Z F G+
      cuspError B L hL F G+continuousError χ hχ A Z F G+
      inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
        (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)) := by
  have H := OriginalEvenBilinear.identity B hχ F G
  unfold cuspError continuousError density
  rw [H]
  ring

/-- Exact finite arithmetic weighted trace, before realizing the particular AFE vectors. -/
theorem finite_identity (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    {κ : Type*} (s : Finset κ) (c : κ→ℂ) (F G : κ→DomainL2 q) :
    (∑p∈s,c p*((inner ℂ (G p) (F p)+inner ℂ (G p) (OriginalReflection.operator χ (F p)))/2))=
      (∑p∈s,c p*cusp B L hL (F p) (G p))+
      (∑p∈s,c p*continuous χ hχ A Z (F p) (G p))+
      (∑p∈s,c p*cuspError B L hL (F p) (G p))+
      (∑p∈s,c p*continuousError χ hχ A Z (F p) (G p))+
      (∑p∈s,c p*inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (G p)))
        (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (F p)))) := by
  simp_rw [identity B hχ L hL A Z,mul_add]
  simp only [Finset.sum_add_distrib]

end DirichletWeylBound.FiniteSpectralCutoffTrace
