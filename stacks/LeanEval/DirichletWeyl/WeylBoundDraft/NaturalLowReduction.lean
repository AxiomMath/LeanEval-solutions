module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalTraceBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticNaturalTraceMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEOffDiagonalBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalLowReduction
open Complex MeasureTheory NaturalMomentComparison

/-- Genuine central nonnegativity is a still-open sign theorem, without a quantitative moment assumption. -/
def CentralNonnegative : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀ B : OriginalCubicSpectralBasis.Basis χ,∀ k,0≤(B.central k).re

/-- The actual residual is chosen from the two established spectral decompositions. -/
def residual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0<T) : ℂ := by
  classical
  exact if hχ : χ^2=1 then ∑'p,QuadraticWeightedPositiveTrace.residual T hT χ hχ p
  else ∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p

/-- Positivity of the actual cubic continuous remainder is a separate open spectral theorem. -/
def ResidualNonnegative : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →χ≠1 →
    ∀ T : ℝ,∀ hT : 0<T,0≤(residual χ T hT).re

/-- Both spectral branches bound the full natural moment, with the common safe factor4π. -/
theorem tested_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0<T)
    (hp : χ.IsPrimitive) (hne : χ≠1) (B : OriginalCubicSpectralBasis.Basis χ)
    (hs : ∀ k,0≤(B.central k).re) (hr : 0≤(residual χ T hT).re)
    (A : ℝ) (hA : 0≤A) (hg : (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p).re≤A) :
    Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) ∧
    moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)≤(4*Real.pi)*A := by
  by_cases hχ : χ^2=1
  · refine ⟨QuadraticNaturalTraceMoment.low_integrable χ T hT hp hχ hne,?_⟩
    have hid:=QuadraticNaturalTraceMoment.low_identity χ T hT B hp hχ hne
    have hc:=NaturalTraceBound.low_cusp_nonneg χ T hT B hp hs
    simp only [residual,dite_eq_left hχ] at hr
    have h : (4*Real.pi)⁻¹*moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)≤A := by linarith
    calc
      _=(4*Real.pi)*((4*Real.pi)⁻¹*moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)) := by field_simp
      _≤_ := mul_le_mul_of_nonneg_left h (by positivity)
  · refine ⟨NaturalTraceMoment.low_integrable χ T hT hp hχ,?_⟩
    have hr' : -(0:ℝ)≤(∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p).re := by
      simpa only [residual,dite_eq_right hχ,neg_zero] using hr
    apply (NaturalTraceBound.low_bound χ T hT B hp hχ hs A 0 hg hr').trans
    nlinarith [Real.pi_pos]

/-- Actual arithmetic geometry and the two explicit sign theorems supply the exact LOW tested producer. -/
theorem low_of_prime_and_signs {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (hs : CentralNonnegative) (hr : ResidualNonnegative) : NaturalMomentEndpoint.LowTestBound := by
  refine ⟨38,by norm_num,?_⟩
  intro η hη
  obtain ⟨Q,K,hQ,hK,hb⟩:=WeightedAFEOffDiagonalBound.exists_geometry_bound hA hprime hη
  refine ⟨max Q 2,(4*Real.pi)*K,by positivity,?_⟩
  intro q hq inst χ hp hn hlarge T hT hlow
  have hq2 : 2≤q := by exact_mod_cast (le_max_right Q 2).trans hlarge
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hTq : T≤(q:ℝ) := hlow.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1/13:ℝ)≤1))
  obtain ⟨B⟩:=OriginalCubicSpectralBasis.nonempty χ hp
  have hg:=(Complex.re_le_norm _).trans (hb q hq2 hq ((le_max_left _ _).trans hlarge) χ hp T hT hTq)
  obtain ⟨hi,hm⟩:=tested_bound χ T (zero_lt_one.trans_le hT) hp hn B
    (hs q χ hp B) (hr q χ hp hn T (zero_lt_one.trans_le hT)) (K*(q:ℝ)^η*T^38) (by positivity) hg
  refine ⟨hi,hm.trans_eq ?_⟩
  rw [Real.rpow_ofNat]
  ring

end DirichletWeylBound.NaturalLowReduction
