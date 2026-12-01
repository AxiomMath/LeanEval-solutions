module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearOriginalNonprincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLowSplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedFamilyAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearFamilySplit
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic

/-- The literal original masked near H series, with all complete arithmetic coefficients. -/
def series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) : ℂ :=
  ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
    (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) z

lemma series_eq_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) :
    series χ T Δ R L M v e k=
      ∑z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
          (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) z := by
  apply tsum_eq_sum
  intro z hz
  simp only [HSeriesMellin.weightedTerm,AdmissibleShortSinhNearHProfile.low,AdmissibleShortSinhNearHProfile.piece,
    AdmissibleShortBroadPhysicalMass.cutoff_zero hz,mul_zero,Complex.ofReal_zero,zero_mul]

/-- Exact original broad low physical family is its complete original masked H series. -/
lemma broad_family_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ R L : ℝ) (M : ℕ) (S : DyadicTailSummation.Index→Finset (Index 4)) :
    AdmissibleShortBroadPhysicalMassBound.family q T M S (AdmissibleShortSinhNearSmoothFamily.low χ T Δ R L)=
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈S v,series χ T Δ R L M v e k := by
  rw [SinhRetainedFamilyAssembly.expand_family]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  rw [series_eq_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [AdmissibleShortSinhNearHProfile.sampled_low χ hχ]
  unfold AdmissibleShortSinhNearSmoothFamily.low
  ring

/-- All original low nearzero principal contributions on the specified right contour. -/
def principalFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ)
    (M K : ℕ) (ρ : Fin 4→ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∑k∈AdmissibleShortMinusResonance.middle q T K v,
      AnisotropicPrincipalProfile.error χ (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ) ρ

/-- Exact principal/nonprincipal split of the literal original low nearzero broad family.
No norm estimate, residue removal or imposed vanishing is used. -/
theorem family_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T Δ R : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hR : 0<R) (L ε : ℝ) (hε : 0<ε)
    (M K : ℕ) (ρ : Fin 4→ℝ) (hρ : ∀i,1<ρ i) :
    AdmissibleShortBroadPhysicalMassBound.family q T M (AdmissibleShortMinusResonance.middle q T K)
      (AdmissibleShortSinhNearSmoothFamily.low χ T Δ R L)=
      principalFamily χ T Δ R L M K ρ+AdmissibleShortSinhNearNonprincipal.family χ T Δ R L ε M K := by
  rw [broad_family_eq_series χ hχ]
  unfold principalFamily AdmissibleShortSinhNearNonprincipal.family
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  exact AdmissibleShortSinhNearLowSplit.series_eq hq χ hχ hΔ hDT hR L M v e k ρ
    (fun _=>1/2+ε) hρ (fun _=>by linarith)
end DirichletWeylBound.AdmissibleShortSinhNearFamilySplit
