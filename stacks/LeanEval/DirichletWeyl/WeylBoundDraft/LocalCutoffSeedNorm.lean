module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.L2Mass
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCompactCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCutoffSeedNorm
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientEnergyCoordinates
open CompactQuotientGreen WeightedCompactPoincare WeightedGradientL2 HyperbolicQuotient CompactOrbitMass
open LocalCutoffCalculus LocalCutoffSeed
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
open scoped ENNReal Topology ContDiff
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Exact compact flat value-plus-energy bound, in the original graph norm. -/
theorem flat_total_le (c : Cutoff) {b : ℝ} (hb : 0 ≤ b)
    (hheight : ∀ z ∈ c.chart, z.im ≤ b) (φ : SmoothSeed) :
    ((∫⁻ z : ℂ in UpperHalfPlane.coe '' c.chart, ENNReal.ofReal (‖coord (wseries ρ φ.val) z‖^2)) +
      ∫⁻ z : ℂ in UpperHalfPlane.coe '' c.chart, ENNReal.ofReal (flatEnergy (wseries ρ φ.val) z)) ≤
      ENNReal.ofReal ((b^2+1) * (transporters (q := q) c.chart c.compact_chart).card *
        ‖originalGraph ρ hρ φ‖^2) := by
  let n : ℝ := (transporters (q := q) c.chart c.compact_chart).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  calc
    _ ≤ ENNReal.ofReal (b^2) * (transporters (q := q) c.chart c.compact_chart).card *
        ENNReal.ofReal (‖value ρ hρ φ‖^2) +
        (transporters (q := q) c.chart c.compact_chart).card * ENNReal.ofReal (‖gradient ρ hρ φ‖^2) :=
      add_le_add (LocalCompactCoordinates.value_le ρ hρ c.chart c.compact_chart hb hheight φ)
        (LocalCompactCoordinates.energy_le ρ hρ c.chart c.compact_chart φ)
    _ = ENNReal.ofReal (b^2*n*‖value ρ hρ φ‖^2 + n*‖gradient ρ hρ φ‖^2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ b^2*n),
        ENNReal.ofReal_mul (sq_nonneg b), ENNReal.ofReal_mul hn]
      simp only [n, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [originalGraph_norm]
      change b^2*n*‖value ρ hρ φ‖^2 + n*‖gradient ρ hρ φ‖^2 ≤
        (b^2+1)*n*(‖value ρ hρ φ‖^2+‖gradient ρ hρ φ‖^2)
      nlinarith [mul_nonneg hn (sq_nonneg ‖value ρ hρ φ‖),
        mul_nonneg (mul_nonneg (sq_nonneg b) hn) (sq_nonneg ‖gradient ρ hρ φ‖)]

/-- Both genuine Euclidean graph coordinates have a single uniform original-graph mass bound. -/
theorem masses_le (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : SmoothSeed,
      (∫⁻ z, ENNReal.ofReal (‖(core ρ c ℓ φ).val z‖^2)) ≤ ENNReal.ofReal (C*‖originalGraph ρ hρ φ‖^2) ∧
      (∫⁻ z, ENNReal.ofReal (‖grad (core ρ c ℓ φ).val z‖^2)) ≤ ENNReal.ofReal (C*‖originalGraph ρ hρ φ‖^2) := by
  obtain ⟨M,hM,hbound⟩ := LocalCutoffBounds.exists_bound c.smooth c.compact
  obtain ⟨b,hb,hheight⟩ := c.exists_height
  let A : ℝ := M^2 * ‖ℓ‖^2
  let B : ℝ := (b^2+1) * (transporters (q := q) c.chart c.compact_chart).card
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨8*A*B, by positivity, fun φ => ?_⟩
  let V := ∫⁻ z : ℂ in UpperHalfPlane.coe '' c.chart, ENNReal.ofReal (‖coord (wseries ρ φ.val) z‖^2)
  let G := ∫⁻ z : ℂ in UpperHalfPlane.coe '' c.chart, ENNReal.ofReal (flatEnergy (wseries ρ φ.val) z)
  have htotal : V + G ≤ ENNReal.ofReal (B * ‖originalGraph ρ hρ φ‖^2) :=
    flat_total_le ρ hρ c hb hheight φ
  have hfinal : ENNReal.ofReal (8*A) * (V+G) ≤ ENNReal.ofReal ((8*A*B)*‖originalGraph ρ hρ φ‖^2) := by
    calc
      _ ≤ ENNReal.ofReal (8*A) * ENNReal.ofReal (B*‖originalGraph ρ hρ φ‖^2) := mul_le_mul' le_rfl htotal
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  constructor
  · change (∫⁻ z, ENNReal.ofReal (‖cut c.η ℓ (coord (wseries ρ φ.val)) z‖^2)) ≤ _
    calc
      _ ≤ ENNReal.ofReal A * V := LocalCutoffMass.value_le ℓ _ c.compact_chart.isClosed.measurableSet
        c.coe_chart.symm.subset hM (fun z => (hbound z).1)
      _ ≤ ENNReal.ofReal (8*A) * (V+G) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) (le_add_right le_rfl)
      _ ≤ _ := hfinal
  · change (∫⁻ z, ENNReal.ofReal (‖grad (cut c.η ℓ (coord (wseries ρ φ.val))) z‖^2)) ≤ _
    exact (LocalCutoffMass.gradient_le c.smooth ℓ
      (contDiffOn_wchart ρ φ.property.1 φ.property.2) c.compact_chart.isClosed.measurableSet
      c.coe_chart.symm.subset hM hbound).trans hfinal

/-- The actual C1c value-gradient pair is uniformly bounded by the ORIGINAL graph norm. -/
theorem exists_graph_bound (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, ∀ φ : SmoothSeed,
      ‖coreToH1 (E := ℂ) (volume : Measure ℂ) (core ρ c ℓ φ)‖ ≤ C * ‖originalGraph ρ hρ φ‖ := by
  obtain ⟨C,hC,h⟩ := masses_le ρ hρ c ℓ
  refine ⟨C+1,fun φ => ?_⟩
  let f : C1c (E := ℂ) := core ρ c ℓ φ
  have hv := EuclideanRellich.L2Mass.norm_le_of_mass_le
    (f := f.val) (C := C) (r := ‖originalGraph ρ hρ φ‖)
    (memLp_of_mem_C1c (μ := (volume : Measure ℂ)) f.property) hC (norm_nonneg _) (h φ).1
  have hg := EuclideanRellich.L2Mass.norm_le_of_mass_le
    (f := grad f.val) (C := C) (r := ‖originalGraph ρ hρ φ‖)
    (memLp_grad_of_mem_C1c (μ := (volume : Measure ℂ)) f.property) hC (norm_nonneg _) (h φ).2
  exact norm_coreToH1_le (E := ℂ) (volume : Measure ℂ) f hv hg

end DirichletWeylBound.LocalCutoffSeedNorm
