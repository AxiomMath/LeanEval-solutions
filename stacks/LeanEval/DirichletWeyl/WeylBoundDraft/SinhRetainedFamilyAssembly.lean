module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhRetainedAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadOuter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhRetainedFamilyAssembly
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhRetainedAssembly

/-- The genuine infinite H series of one original shell; the broad support makes it finite. -/
def series {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ) : ℂ :=
  ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
    (AdmissibleShortSinhHProfile.profile χ T Δ R r M v e k σ) z

lemma series_eq_sum {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ) :
    series χ T Δ R r M v e k σ=
      ∑z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
          (AdmissibleShortSinhHProfile.profile χ T Δ R r M v e k σ) z := by
  apply tsum_eq_sum
  intro z hz
  simp only [HSeriesMellin.weightedTerm,AdmissibleShortSinhHProfile.profile,
    AdmissibleShortBroadPhysicalMass.cutoff_zero hz,mul_zero,Complex.ofReal_zero,zero_mul]

/-- A test-independent expansion of the actual broad physical mass into its actual packets. -/
lemma expand_family (q : ℕ)(T : ℝ)(M : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4))
    (f : DyadicTailSummation.Index→Signs→GlobalHSeries.Index→ℂ) :
    AdmissibleShortBroadPhysicalMassBound.family q T M S f=
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈S v,
        ∑z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
          AdmissibleShortHFullFamily.coefficient q v*
            ((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ)*f v e z := by
  unfold AdmissibleShortBroadPhysicalMassBound.family
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  simp only [AdmissibleShortBroadPhysicalMass.mass,AdmissibleShortPhysicalMass.mass,
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Finite original d, sign, packet and inward-shell family, with both actual cosine signs. -/
def family {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M N : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑k∈S v,
    ∑n∈Finset.range N,(series χ T Δ R (SinhDyadicMass.radius n) M v e k 1+
      series χ T Δ R (SinhDyadicMass.radius n) M v e k (-1))

/-- Exact original broad retained arithmetic family is its true outer family plus actual
shell H series. Nothing is discarded and the depth is uniform over every original packet. -/
theorem family_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive){T Δ R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(M N : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4))
    (hcenter : ∀v,∀k∈S v,AdmissibleShortPhysicalBranches.physicalX q v k≤8*T)
    (hN : 32*T*SinhDyadicMass.radius N≤R) :
    AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ R M S 1=
      AdmissibleShortSinhBroadOuter.family χ T Δ R M S+family χ T Δ R M N S := by
  unfold AdmissibleShortSinhBroadPhysical.familyPiece AdmissibleShortSinhBroadOuter.family family
  rw [expand_family,expand_family]
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [sampled_split χ hχ hΔ hDT hR M v e k (hcenter v k hk) N hN,sampled_outer χ hχ]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_add_distrib,←series_eq_sum,←series_eq_sum]

end DirichletWeylBound.SinhRetainedFamilyAssembly
