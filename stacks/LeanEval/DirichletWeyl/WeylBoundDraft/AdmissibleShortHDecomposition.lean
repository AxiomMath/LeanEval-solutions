module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePositiveOctants

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHDecomposition
open HOctantPoisson GlobalHSeries

/-- The literal original Poisson sum over complementary moduli and a signed frequency cube. -/
def finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ) : ℂ :=
  ∑r∈PositiveFourReindex.initial R,∑m∈FrequencyLatticeTail.box (M:ℝ),
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r m

/-- Exactly those original frequencies having at least one zero coordinate, counted once. -/
def zeroResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ) : ℂ :=
  ∑r∈PositiveFourReindex.initial R,∑m∈FrequencyLatticeTail.box (M:ℝ),
    zeroPart (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m

/-- Exact NEWshort decomposition into the actual zero-frequency residual and eight literal H profiles. -/
theorem finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(R M : ℕ) :
    finite χ b T Δ d n R M=zeroResidual χ b T Δ d n R M+
      ∑e : Signs,∑'v : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortHFinite.profile χ b T Δ d n e ![M,M,M,R]) v := by
  classical
  unfold finite
  have hs : (∑r∈PositiveFourReindex.initial R,∑m∈FrequencyLatticeTail.box (M:ℝ),
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r m)=
      ∑r∈PositiveFourReindex.initial R,
        ((∑m∈FrequencyLatticeTail.box (M:ℝ),zeroPart
          (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m)+
          ∑e : Signs,∑k∈FinitePositiveOctants.box M,
            AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r (octant e k)) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact FinitePositiveOctants.sum_eq_zero_add_octants M _
  rw [hs,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [←AdmissibleShortHFinite.sum_eq χ hχ]
  simpa only [PositiveFourReindex.frequency_equivalence] using
    (FinitePositiveOctants.box_reindex R M (fun v =>
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b v.2.2
      (octant e (HActualMellin.frequency v)))).symm

/-- The nonunit part of all eight nonzero octants is an explicitly defined residual. -/
def nonunitResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ) : ℂ :=
  ∑e : Signs,AdmissibleShortHFinite.nonunitResidual χ b T Δ d n e ![M,M,M,R]

lemma nonunitResidual_eq_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(R M : ℕ) :
    nonunitResidual χ b T Δ d n R M=0 := by
  classical
  apply Finset.sum_eq_zero
  intro e he
  exact AdmissibleShortHFinite.nonunitResidual_eq_zero χ hχ b T Δ d n e _

end DirichletWeylBound.AdmissibleShortHDecomposition
