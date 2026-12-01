module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import Mathlib.Topology.Order.DenselyOrdered

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspStripMeasure
open MeasureTheory CuspScaling CuspEndDisjointness HyperbolicQuotient
open scoped Pointwise ENNReal
variable {q : ℕ} [NeZero q]

theorem measurable_strip (Y : ℝ) : MeasurableSet (strip Y) := by
  exact (measurableSet_le measurable_const UpperHalfPlane.continuous_re.measurable).inter
    ((measurableSet_lt UpperHalfPlane.continuous_re.measurable measurable_const).inter
      (measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable))

theorem vertical_null (a : ℝ) : volume {z : UpperHalfPlane | z.re = a} = 0 := by
  apply volume_eq_zero_of_coe_image
  apply measure_mono_null (t := {z : ℂ | z.re = a})
  · rintro _ ⟨z,hz,rfl⟩
    exact hz
  · exact complex_vertical_null a

theorem horizontal_null (a : ℝ) : volume {z : UpperHalfPlane | z.im = a} = 0 := by
  apply volume_eq_zero_of_coe_image
  apply measure_mono_null (t := {z : ℂ | z.im = a})
  · rintro _ ⟨z,hz,rfl⟩
    exact hz
  · have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
      ((Set.univ : Set ℝ) ×ˢ {a})
    simpa [Set.preimage,Measure.volume_eq_prod,Measure.prod_prod] using h

/-- Three coordinate lines containing every boundary point of the normalized strip. -/
def boundary (Y : ℝ) : Set UpperHalfPlane :=
  {z | z.re = 0} ∪ {z | z.re = 1} ∪ {z | z.im = Y}

theorem measurable_boundary (Y : ℝ) : MeasurableSet (boundary Y) := by
  exact ((isClosed_eq UpperHalfPlane.continuous_re continuous_const).measurableSet.union
    (isClosed_eq UpperHalfPlane.continuous_re continuous_const).measurableSet).union
    (isClosed_eq UpperHalfPlane.continuous_im continuous_const).measurableSet

theorem boundary_null (Y : ℝ) : volume (boundary Y) = 0 :=
  measure_union_null (measure_union_null (vertical_null 0) (vertical_null 1)) (horizontal_null Y)

theorem frontier_strip_subset (Y : ℝ) : frontier (strip Y) ⊆ boundary Y := by
  have hs : strip Y = (UpperHalfPlane.re ⁻¹' Set.Ico (0:ℝ) 1) ∩
      (UpperHalfPlane.im ⁻¹' Set.Ioi Y) := by ext z; simp [strip]; tauto
  rw [hs]
  intro z hz
  rcases frontier_inter_subset _ _ hz with hz | hz
  · have h := UpperHalfPlane.continuous_re.frontier_preimage_subset (Set.Ico (0:ℝ) 1) hz.1
    rw [frontier_Ico (by norm_num : (0:ℝ) < 1)] at h
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · have h := UpperHalfPlane.continuous_im.frontier_preimage_subset (Set.Ioi Y) hz.2
    rw [frontier_Ioi] at h
    exact Or.inr h

theorem frontier_strip_null (Y : ℝ) : volume (frontier (strip Y)) = 0 :=
  measure_mono_null (frontier_strip_subset Y) (boundary_null Y)

/-- Width-normalized real scaling preserves actual hyperbolic volume exactly. -/
theorem scaling_measurePreserving (σ : KloostermanCosets.SL2) :
    MeasurePreserving (fun z : UpperHalfPlane => scaling q σ • z) volume volume :=
  measurePreserving_smul (scaling q σ) volume

theorem scaling_pullback (σ : KloostermanCosets.SL2) (s : Set UpperHalfPlane) :
    volume ((fun z : UpperHalfPlane => scaling q σ • z) ⁻¹' s) = volume s :=
  measure_preimage_smul volume (scaling q σ) s

theorem scaled_strip_measurable (σ : KloostermanCosets.SL2) (Y : ℝ) :
    MeasurableSet (scaling q σ • strip Y) := (measurable_strip Y).const_smul _

/-- Exact restricted pushforward, ready for integrals in normalized cusp coordinates. -/
theorem scaling_restrict (σ : KloostermanCosets.SL2) (Y : ℝ) :
    Measure.map (fun z : UpperHalfPlane => scaling q σ • z) (volume.restrict (strip Y)) =
      volume.restrict (scaling q σ • strip Y) := by
  have h := Measure.restrict_map (μ := volume) (scaling_measurePreserving (q := q) σ).measurable (scaled_strip_measurable (q := q) σ Y)
  rw [(scaling_measurePreserving (q := q) σ).map_eq] at h
  have he : (fun z : UpperHalfPlane => scaling q σ • z) ⁻¹' (scaling q σ • strip Y) = strip Y := by
    ext z
    simp
  rw [he] at h
  exact h.symm

theorem scaled_boundary_null (σ : KloostermanCosets.SL2) (Y : ℝ) :
    volume (scaling q σ • boundary Y) = 0 := by
  rw [measure_smul]
  exact boundary_null Y

end DirichletWeylBound.CuspStripMeasure
