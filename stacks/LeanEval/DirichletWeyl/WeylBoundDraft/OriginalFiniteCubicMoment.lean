module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteWeightedCubicSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalUnifiedCubicAFE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFiniteCubicMoment
open Complex OriginalCubicSpectralBasis OriginalCubicSpectralBasis.Basis
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable (b : Basis χ)

/-- Raw original Fourier spectral multiplier: literal norm(rho(1)) squared times the test. -/
def multiplier (w : ℝ → ℂ) (i : b.ι) : ℂ :=
  (‖OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1‖^2:ℝ)*w (b.lam i)

/-- The actual piecewise ordinary/exceptional cubic term of one vector of the common basis. -/
def term (i : b.ι) : EisensteinAFE.CubicIndex q → ℂ :=
  OriginalUnifiedCubicAFE.cubicTerm χ (b.vector i) (b.lam i) (b.he i)

/-- Literal finite even spectral cubic moment of actual parity-selected central values. -/
def moment (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) : ℂ :=
  ∑ i∈b.evenCutoff L hL,multiplier b w i*b.central i^3

/-- Finite spectral coefficient inside the absolutely convergent four-index AFE. -/
def seriesTerm (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  ∑ i∈b.evenCutoff L hL,multiplier b w i*term b i p

/-- Absolute convergence is proved separately for every actual original vector. -/
lemma summable_norm_term (i : b.ι) : Summable (fun p => ‖term b i p‖) :=
  OriginalUnifiedCubicAFE.summable_norm χ (b.vector i) (b.lam i) (b.he i) (b.e i).property

/-- The finite spectral sum has a genuinely absolutely convergent full cubic AFE series. -/
lemma summable_norm_series (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) :
    Summable (fun p => ‖seriesTerm b L hL w p‖) :=
  FiniteWeightedCubicSeries.summable_norm (b.evenCutoff L hL) (multiplier b w) (term b)
    (fun i _ => summable_norm_term b i)

/-- The even basis-vector cubic identity uses that vector's own prime and parity equations. -/
lemma central_cube (hχ : χ.IsPrimitive) (i : b.ι) (hi : b.parity i=1) :
    b.central i^3=4*∑'p,term b i p := by
  have hr : OriginalReflection.operator χ (b.vector i).val=(b.vector i).val := by
    change OriginalReflection.operator χ (b.e i).val=(b.e i).val
    rw [b.reflection i,hi,Complex.ofReal_one,one_smul]
  simpa only [central,hi,Complex.ofReal_one,term] using
    OriginalUnifiedCubicAFE.cubic_eq_four_tsum χ (b.vector i) (b.lam i) (b.he i)
      hχ (b.e i).property (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i) hr

/-- The exact finite cusp moment is four times the full absolutely convergent cubic sum. -/
theorem moment_eq_four_tsum (hχ : χ.IsPrimitive) (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) :
    moment b L hL w=4*∑'p,seriesTerm b L hL w p :=
  FiniteWeightedCubicSeries.sum_eq_four_tsum (b.evenCutoff L hL) (multiplier b w) b.central (term b)
    (fun i _ => summable_norm_term b i)
    (fun i hi => central_cube b hχ i ((b.mem_evenCutoff L hL i).mp hi).2)

/-- Odd central vanishing permits the identical finite moment over the entire actual cutoff. -/
theorem moment_eq_all (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) :
    moment b L hL w=∑ i∈b.cutoff L hL,multiplier b w i*b.central i^3 := by
  classical
  unfold moment evenCutoff
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hne : b.parity i≠1 := by simpa only [Finset.mem_filter,hi,true_and] using hn
  rw [b.central_odd i ((b.sign i).resolve_left hne)]
  simp

/-- The original d,n1,n2,n3 indexing is retained without a conditional summation convention. -/
theorem moment_eq_four_series (hχ : χ.IsPrimitive) (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) :
    moment b L hL w=4*∑'d : {d : ℕ+ // d.val.Coprime q},∑'n1 : ℕ+,∑'n2 : ℕ+,∑'n3 : ℕ+,
      ∑ i∈b.evenCutoff L hL,multiplier b w i*
        (OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i) n1.val*
          OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i) (n2.val*n3.val)/
          ((d.val.val:ℂ)*(Real.sqrt ((n1.val*n2.val*n3.val:ℕ):ℝ):ℂ))*
          OriginalUnifiedCubicAFE.weight χ 1 (b.lam i) (n1.val/q)*
          OriginalUnifiedCubicAFE.weight χ 2 (b.lam i) (((d.val.val^2*n2.val*n3.val:ℕ):ℝ)/(q:ℝ)^2)) := by
  have hs := (summable_norm_series b L hL w).of_norm
  rw [moment_eq_four_tsum b hχ L hL w,hs.tsum_prod]
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod]
  rfl

end DirichletWeylBound.OriginalFiniteCubicMoment
