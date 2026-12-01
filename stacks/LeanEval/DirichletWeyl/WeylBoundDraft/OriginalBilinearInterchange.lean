module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBilinearNormBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.L1SeriesInterchange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalBilinearInterchange
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {κ : Type*}
    (c : κ→ℂ) (F G : κ→DomainL2 q)

/-- The actual weighted even cusp coefficient for one arithmetic and one spectral index. -/
def cusp (B : Basis χ) (p : κ) (k : B.ι) : ℂ := c p*OriginalEvenBilinear.cuspProduct B (F p) (G p) k

/-- The selected density is the actual Hilbert-channel pairing, with conjugation in the left vector. -/
def density (hχ : χ^2≠1) (p : κ) (t : ℝ) : ℂ := c p*FiniteSpectralCutoffTrace.density χ hχ (F p) (G p) t

/-- The residual is the actual complex orthogonal-complement pairing. -/
def residual (hχ : χ^2≠1) (p : κ) : ℂ := c p*
  inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (G p)))
    (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (F p)))

/-- The actual even geometric pairing is formed separately for each arithmetic index. -/
def geometry (p : κ) : ℂ := c p*((inner ℂ (G p) (F p)+
  inner ℂ (G p) (OriginalReflection.operator χ (F p)))/2)

lemma cusp_row (B : Basis χ) (p : κ) : Summable (fun k => ‖cusp c F G B p k‖) := by
  simpa only [cusp,norm_mul] using (OriginalEvenBilinear.summable_norm B (F p) (G p)).mul_left ‖c p‖

lemma cusp_row_bound (B : Basis χ) (p : κ) :
    (∑'k,‖cusp c F G B p k‖)≤‖c p‖*‖F p‖*‖G p‖ := by
  simp only [cusp,norm_mul,tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left (OriginalBilinearNormBounds.cusp B (F p) (G p)) (norm_nonneg _)

variable (hs : Summable (fun p => ‖c p‖*‖F p‖*‖G p‖))
include hs

/-- Explicit ambient norm-product summability controls the joint arithmetic/cusp absolute series. -/
lemma cusp_joint (B : Basis χ) : Summable (fun z:κ×B.ι => ‖cusp c F G B z.1 z.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨cusp_row c F G B,Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
    (cusp_row_bound c F G B) hs⟩

lemma cusp_outer (B : Basis χ) : Summable (fun p => ‖∑'k,cusp c F G B p k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  exact (norm_tsum_le_tsum_norm (cusp_row c F G B p)).trans (cusp_row_bound c F G B p)

/-- The two infinite cusp index sums may actually be exchanged. -/
lemma cusp_exchange (B : Basis χ) : (∑'p,∑'k,cusp c F G B p k)=∑'k,∑'p,cusp c F G B p k :=
  (Summable.tsum_comm (f:=fun p k => cusp c F G B p k) (cusp_joint c F G hs B).of_norm).symm

omit hs in
lemma density_integrable (hχ : χ^2≠1) (p : κ) : Integrable (density c F G hχ p) :=
  (FiniteSpectralCutoffTrace.integrable_density χ hχ (F p) (G p)).const_mul (c p)

omit hs in
lemma density_bound (hχ : χ^2≠1) (p : κ) :
    (∫t:ℝ,‖density c F G hχ p t‖)≤(2*Real.pi)*(‖c p‖*‖F p‖*‖G p‖) := by
  simp only [density,norm_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (OriginalBilinearNormBounds.continuous hχ (F p) (G p))
    (norm_nonneg _)).trans_eq (by ring)

/-- True summability of the selected L1 norms, retaining its 2pi normalization. -/
lemma density_norm_sum (hχ : χ^2≠1) : Summable (fun p => ∫t:ℝ,‖density c F G hχ p t‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (density_bound c F G hχ) (hs.mul_left (2*Real.pi))

lemma density_integral_sum (hχ : χ^2≠1) : Summable (fun p => ‖∫t:ℝ,density c F G hχ p t‖) :=
  (density_norm_sum c F G hs hχ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_integral_le_integral_norm _)

lemma residual_sum (B : Basis χ) (hχ : χ^2≠1) : Summable (fun p => ‖residual c F G hχ p‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  simpa only [residual,norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left
    (OriginalBilinearNormBounds.residual B hχ (F p) (G p)) (norm_nonneg (c p))

omit [NeZero q] in
lemma geometry_sum : Summable (fun p => ‖geometry (χ:=χ) c F G p‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  simpa only [geometry,norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left
    (OriginalBilinearNormBounds.geometry (χ:=χ) (F p) (G p)) (norm_nonneg (c p))

variable [Countable κ]

/-- The actual selected arithmetic series converges absolutely almost everywhere. -/
lemma ae_density_norm (hχ : χ^2≠1) : ∀ᵐt:ℝ,Summable (fun p => ‖density c F G hχ p t‖) :=
  L1SeriesInterchange.ae_summable_norm _ (density_integrable c F G hχ) (density_norm_sum c F G hs hχ)

/-- Tonelli gives integrability of the actual sum of absolute selected densities. -/
lemma integrable_density_norm_sum (hχ : χ^2≠1) : Integrable (fun t:ℝ => ∑'p,‖density c F G hχ p t‖) :=
  L1SeriesInterchange.integrable_norm_sum _ (density_integrable c F G hχ) (density_norm_sum c F G hs hχ)

lemma integrable_density_sum (hχ : χ^2≠1) : Integrable (fun t:ℝ => ∑'p,density c F G hχ p t) :=
  L1SeriesInterchange.integrable_sum _ (density_integrable c F G hχ) (density_norm_sum c F G hs hχ)

/-- The actual selected integral and arithmetic sum commute by the proved L1 criterion. -/
lemma density_exchange (hχ : χ^2≠1) : (∑'p,∫t:ℝ,density c F G hχ p t)=∫t:ℝ,∑'p,density c F G hχ p t :=
  (L1SeriesInterchange.hasSum_integral _ (density_integrable c F G hχ) (density_norm_sum c F G hs hχ)).tsum_eq

/-- Infinite arithmetic trace criterion for actual vectors; every infinite sum and integral has been justified. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) :
    (∑'p,geometry (χ:=χ) c F G p)=(∑'k,∑'p,cusp c F G B p k)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,∑'p,density c F G hχ p t)+(∑'p,residual c F G hχ p) := by
  have he (p:κ) : geometry (χ:=χ) c F G p=(∑'k,cusp c F G B p k)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,density c F G hχ p t)+residual c F G hχ p := by
    rw [geometry,OriginalEvenBilinear.identity B hχ (F p) (G p)]
    simp only [cusp,density,residual,FiniteSpectralCutoffTrace.density,tsum_mul_left,integral_const_mul,Complex.real_smul]
    ring
  simp_rw [he]
  rw [((cusp_outer c F G hs B).of_norm.add ((density_integral_sum c F G hs hχ).of_norm.const_smul _)).tsum_add
    (residual_sum c F G hs B hχ).of_norm,
    (cusp_outer c F G hs B).of_norm.tsum_add ((density_integral_sum c F G hs hχ).of_norm.const_smul _),
    (density_integral_sum c F G hs hχ).of_norm.tsum_const_smul _,cusp_exchange c F G hs B,density_exchange c F G hs hχ]

end DirichletWeylBound.OriginalBilinearInterchange
