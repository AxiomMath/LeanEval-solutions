module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspQuotientEnds
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStripMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspChartDomain
open Matrix Matrix.SpecialLinearGroup CuspScaling CuspStabilizer CuspEndDisjointness
open CuspCompactCore CuspQuotientEnds CuspStripMeasure RationalCuspAtlas HyperbolicQuotient
open CongruenceSubgroup KloostermanCosets MeasureTheory
open scoped MatrixGroups Pointwise ENNReal
variable {q : ℕ} [NeZero q]

/-- The genuine union of one half-open chart for each cusp. -/
def charts (q : ℕ) [NeZero q] (Y : ℝ) : Set UpperHalfPlane :=
  ⋃ i : Orbits q, scaling q (matrix i) • strip Y

theorem charts_measurable (Y : ℝ) : MeasurableSet (charts q Y) :=
  MeasurableSet.iUnion (fun i => scaled_strip_measurable (matrix i) Y)

theorem charts_subset_ends (Y : ℝ) : charts q Y ⊆ ends (q := q) Y := by
  rintro z hz
  obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
  refine ⟨i,1,w,hw.2.2,?_⟩
  simp

theorem ends_effective_iff (Y : ℝ) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    g • z ∈ ends (q := q) Y ↔ z ∈ ends (q := q) Y := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  constructor
  · intro h
    have hh := ends_smul a⁻¹ h
    change mapGL ℝ a.val⁻¹ • (mapGL ℝ a.val • z) ∈ ends Y at hh
    simpa only [map_inv,inv_smul_smul] using hh
  · exact ends_smul a

/-- Every point of the end set can be moved into one actual half-open cusp chart. -/
theorem charts_cover (Y : ℝ) (z : UpperHalfPlane) (hz : z ∈ ends (q := q) Y) :
    ∃ g : effectiveGamma0 q, g • z ∈ charts q Y := by
  have hp : projection q z ∈ quotientEnds q Y := ⟨z,hz,rfl⟩
  rw [quotientEnds_strip_range] at hp
  obtain ⟨⟨i,w⟩,he⟩ := hp
  obtain ⟨g,hg⟩ := Quotient.exact he
  refine ⟨g,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  change g • z = scaling q (matrix i) • w.val at hg
  rw [hg]
  exact ⟨w.val,w.property,rfl⟩

/-- High cusp points have trivial stabilizer in the actual effective Gamma0 group. -/
theorem high_effective_free (σ : KloostermanCosets.SL2) (g : Gamma0 q) {Y : ℝ} (hY : 1 ≤ Y)
    (z : UpperHalfPlane) (hz : Y < z.im)
    (he : mapGL ℝ g.val • (scaling q σ • z) = scaling q σ • z) : gamma0Projection q g = 1 := by
  have hs := high_ends_stabilizer σ g hY z z hz hz he
  obtain ⟨n,hn | hn⟩ := (stabilizer_shape q σ g).mp hs
  all_goals
    have ht : mapGL ℝ ((generator q σ)^n).val • (scaling q σ • z) = scaling q σ • z := by
      first
      | simpa only [hn] using he
      | have hv : g.val = -((generator q σ)^n).val := by
          rw [hn]
          change (-1:KloostermanCosets.SL2) * ((generator q σ)^n).val = _
          exact neg_one_mul _
        rw [hv] at he
        change -((generator q σ)^n).val • (scaling q σ • z) = _ at he
        rw [ModularGroup.SL_neg_smul] at he
        exact he
    rw [← scaling_conjugates_zpow,mul_smul,mul_smul,inv_smul_smul,translation_smul] at ht
    have ht' := MulAction.injective (scaling q σ) ht
    have hre := congrArg UpperHalfPlane.re ht'
    rw [UpperHalfPlane.vadd_re] at hre
    have hn0 : n = 0 := by exact_mod_cast (show (n:ℝ) = 0 by linarith)
    subst n
    apply (gamma0Projection_eq_one_iff g).mpr
  · left
    simp [hn]
  · right
    rw [hn]
    change (-1:KloostermanCosets.SL2) * ((generator q σ)^0).val = -1
    simp

theorem charts_eq_one {Y : ℝ} (hY : 1 ≤ Y) (g : effectiveGamma0 q)
    {z : UpperHalfPlane} (hz : z ∈ charts q Y) (hgz : g • z ∈ charts q Y) : g = 1 := by
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨j,v,hv,hvEq⟩ := Set.mem_iUnion.mp hgz
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  have he : mapGL ℝ a.val • (scaling q (matrix i) • u) = scaling q (matrix j) • v := hvEq.symm
  have hij := high_ends_index i j a hY u v hu.2.2 hv.2.2 he
  subst j
  have hquot : (⟦scaling q (matrix i) • u⟧ : Gamma0Quotient q) = ⟦scaling q (matrix i) • v⟧ := by
    apply Eq.symm
    apply Quotient.sound
    exact ⟨gamma0Projection q a,he⟩
  have hp := quotient_strip_injective (q := q) hY (a₁ := (i,⟨u,hu⟩)) (a₂ := (i,⟨v,hv⟩)) hquot
  have huv : u = v := congrArg (fun x : Orbits q × strip Y => x.2.val) hp
  subst v
  exact high_effective_free (matrix i) a hY u hu.2.2 he

theorem charts_pairwise {Y : ℝ} (hY : 1 ≤ Y) :
    Pairwise (fun i j : Orbits q => Disjoint (scaling q (matrix i) • strip Y)
      (scaling q (matrix j) • strip Y)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  apply hij
  apply high_ends_index i j (1:Gamma0 q) hY u v hu.2.2 hv.2.2
  simpa using he.symm

/-- An actual fundamental domain with every high cusp strip explicitly included. -/
def adaptedDomain (q : ℕ) [NeZero q] (Y : ℝ) : Set UpperHalfPlane :=
  charts q Y ∪ (gamma0Domain q \ ends (q := q) Y)

theorem adapted_measurable (Y : ℝ) : MeasurableSet (adaptedDomain q Y) :=
  (charts_measurable Y).union ((measurableSet_gamma0Domain q).diff (ends_open Y).measurableSet)

theorem adapted_eq_one {Y : ℝ} (hY : 1 ≤ Y) (g : effectiveGamma0 q)
    {z : UpperHalfPlane} (hz : z ∈ adaptedDomain q Y) (hgz : g • z ∈ adaptedDomain q Y) : g = 1 := by
  rcases hz with hz | hz <;> rcases hgz with hgz | hgz
  · exact charts_eq_one hY g hz hgz
  · exact (hgz.2 ((ends_effective_iff Y g z).mpr (charts_subset_ends Y hz))).elim
  · exact (hz.2 ((ends_effective_iff Y g z).mp (charts_subset_ends Y hgz))).elim
  · exact eq_one_of_subgroupDomain _ g hz.1 hgz.1

theorem adapted_fundamental {Y : ℝ} (hY : 1 ≤ Y) :
    IsFundamentalDomain (effectiveGamma0 q) (adaptedDomain q Y) volume := by
  apply IsFundamentalDomain.mk'' (adapted_measurable Y).nullMeasurableSet
  · filter_upwards [(gamma0Domain_fundamental q).ae_covers] with z hz
    by_cases he : z ∈ ends (q := q) Y
    · obtain ⟨g,hg⟩ := charts_cover Y z he
      exact ⟨g,Or.inl hg⟩
    · obtain ⟨g,hg⟩ := hz
      exact ⟨g,Or.inr ⟨hg,fun h => he ((ends_effective_iff Y g z).mp h)⟩⟩
  · intro g hg
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact hg (adapted_eq_one hY g hw hz)
  · intro g
    exact (measurePreserving_smul g volume).quasiMeasurePreserving

/-- Integration over the original quotient tail equals integration over the actual chart union. -/
theorem tail_lintegral_eq {Y : ℝ} (hY : 1 ≤ Y) (f : UpperHalfPlane → ℝ≥0∞)
    (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = f z) :
    (∫⁻ z in gamma0Domain q ∩ ends (q := q) Y, f z) = ∫⁻ z in charts q Y, f z := by
  have hi := (gamma0Domain_fundamental q).setLIntegral_eq (adapted_fundamental (q := q) hY)
    ((ends (q := q) Y).indicator f) (fun g z => by
      by_cases hz : z ∈ ends (q := q) Y
      · rw [Set.indicator_of_mem ((ends_effective_iff Y g z).mpr hz),Set.indicator_of_mem hz,hf]
      · rw [Set.indicator_of_notMem (fun h => hz ((ends_effective_iff Y g z).mp h)),Set.indicator_of_notMem hz])
  rw [lintegral_indicator (ends_open Y).measurableSet,
    lintegral_indicator (ends_open Y).measurableSet] at hi
  rw [Measure.restrict_restrict (ends_open Y).measurableSet,
    Measure.restrict_restrict (ends_open Y).measurableSet] at hi
  have he : ends (q := q) Y ∩ adaptedDomain q Y = charts q Y := by
    ext z
    constructor
    · rintro ⟨hz,hz' | hz'⟩
      · exact hz'
      · exact (hz'.2 hz).elim
    · intro hz
      exact ⟨charts_subset_ends Y hz,Or.inl hz⟩
  rw [he,Set.inter_comm (ends (q := q) Y) (gamma0Domain q)] at hi
  exact hi

end DirichletWeylBound.CuspChartDomain
