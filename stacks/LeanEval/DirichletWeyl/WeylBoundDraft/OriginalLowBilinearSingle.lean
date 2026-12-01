module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowBilinearSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowBilinearSingle
open Real Complex MeasureTheory OriginalKLLowTest OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate

/-- The literal single positive-index twisted low-test vector. -/
def vector (T : ℝ) (hT : 0<T) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n) :=
  OriginalLowTestHilbert.vector T hT χ ({()}:Finset Unit) (fun _ => 1) (fun _ => n) (fun _ => hn)

/-- The character twist and collision diagonal are retained in the full signed single-pair geometry. -/
def geometry (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) : ℂ :=
  χ (m:ZMod q)*conj (χ (n:ZMod q))*(OriginalLowPlusGram.value T χ n m+
    ∑'r:ℕ+,OriginalOppositeModulusLimit.term χ n m (seed T) (seed T) r)/2

/-- The exact real canonical cusp factors, in the algebraic orientation A(n) times A(m). -/
def cusp (T : ℝ) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (B : Basis χ)
    (n m : ℕ) (j : B.ι) : ℂ :=
  if B.parity j=1 then
    ((‖OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1‖^2*
      OriginalLowSpectralWeight.weight T (B.lam j):ℝ):ℂ)*
      OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) n*
      OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) m
  else 0

/-- The selected single-pair continuous density, with its original minus-t orientation. -/
def density (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) (t : ℝ) : ℂ :=
  ((ActualFrickeDensity.actualDensity χ t*(SpectralTest.lowTest T (t:ℂ)).re:ℝ):ℂ)*
    conj (EisensteinHecke.coefficient q χ (-t) n)*EisensteinHecke.coefficient q χ (-t) m

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n m : ℕ) (hn : 0<n) (hm : 0<m)

lemma geometry_eq : OriginalLowBilinearGeometry.geometry T χ ({()}:Finset Unit)
    (fun _ => 1) (fun _ => n) ({()}:Finset Unit) (fun _ => 1) (fun _ => m)=geometry T χ n m := by
  simp only [OriginalLowBilinearGeometry.geometry,OriginalLowBilinearGeometry.same,
    OriginalLowBilinearGeometry.opposite,Finset.sum_singleton,OriginalLowPlusFinite.amplitude,
    one_mul,starRingEnd_self_apply,geometry]
  ring

include hn hm in
lemma cusp_eq (B : Basis χ) (j : B.ι) : OriginalLowBilinearSpectrum.cusp T χ ({()}:Finset Unit)
    (fun _ => 1) (fun _ => n) ({()}:Finset Unit) (fun _ => 1) (fun _ => m) B j=cusp T B n m j := by
  classical
  unfold OriginalLowBilinearSpectrum.cusp cusp
  split_ifs
  · simp only [OriginalCuspCommonCoefficient.polynomial,Finset.sum_singleton,one_mul,
      OriginalCuspCommonCoefficient.conj_coefficient χ (B.vector j) (B.lam j) (B.he j)
        (fun p => B.μ p j) (B.laws j) n hn,
      OriginalCuspCommonCoefficient.conj_coefficient χ (B.vector j) (B.lam j) (B.he j)
        (fun p => B.μ p j) (B.laws j) m hm]
    ring
  · rfl

lemma density_eq (t : ℝ) : OriginalLowBilinearSpectrum.density T χ ({()}:Finset Unit)
    (fun _ => 1) (fun _ => n) ({()}:Finset Unit) (fun _ => 1) (fun _ => m) t=density T χ n m t := by
  simp only [OriginalLowBilinearSpectrum.density,OriginalFrickeCommonBessel.heckePolynomial,
    Finset.sum_singleton,one_mul,starRingEnd_self_apply,density]
  ring

/-- The first-Fourier-zero branch remains present and contributes zero through actual normalization. -/
lemma cusp_zero_first (B : Basis χ) (j : B.ι)
    (h₁ : OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1=0) :
    cusp T B n m j=0 ∧
      ∀k:ℕ,OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) k=0 := by
  refine ⟨?_,(OriginalCuspCommonCoefficient.zero_branch χ (B.vector j) (B.lam j) (B.he j)
    (fun p => B.μ p j) (B.laws j) h₁).2⟩
  simp [cusp,h₁]

include hT hn hm in
lemma summable_cusp (B : Basis χ) : Summable (fun j => ‖cusp T B n m j‖) := by
  simpa only [cusp_eq T χ n m hn hm] using
    OriginalLowBilinearSpectrum.summable_cusp T hT χ ({()}:Finset Unit) (fun _ => 1) (fun _ => n)
      (fun _ => hn) ({()}:Finset Unit) (fun _ => 1) (fun _ => m) (fun _ => hm) B

include hT hn hm in
lemma integrable_density (hχ : χ^2≠1) : Integrable (density T χ n m) := by
  apply (OriginalLowBilinearSpectrum.integrable_density T hT χ
    ({()}:Finset Unit) (fun _ => 1) (fun _ => n) (fun _ => hn)
    ({()}:Finset Unit) (fun _ => 1) (fun _ => m) (fun _ => hm) hχ n m hn hm (fun _ => le_rfl) (fun _ => le_rfl)).congr
  exact Filter.Eventually.of_forall (density_eq T χ n m)

/-- Actual even two-index trace with real A(n)A(m), selected product and genuine complex residual. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) : geometry T χ n m=
    (∑'j,cusp T B n m j)+(2*Real.pi)⁻¹ • (∫t:ℝ,density T χ n m t)+
    inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (vector T hT χ m hm)))
      (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (vector T hT χ n hn))) := by
  simpa only [geometry_eq,cusp_eq T χ n m hn hm,density_eq,vector] using
    OriginalLowBilinearSpectrum.identity T hT χ ({()}:Finset Unit) (fun _ => 1) (fun _ => n)
      (fun _ => hn) ({()}:Finset Unit) (fun _ => 1) (fun _ => m) (fun _ => hm) B hχ
      n m hn hm (fun _ => le_rfl) (fun _ => le_rfl)

end DirichletWeylBound.OriginalLowBilinearSingle
