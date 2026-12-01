module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicColumnPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspParabolicCoordinates
open Classical Complex UpperHalfPlane Set MeasureTheory
open AllCuspLogPackets AllCuspNormalizedContinuation AllCuspColumnSpatial PoincareUnfolding
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma automorphic (j : SingularCusp χ) (s : ℂ) :
    IsAutomorphic χ (fun z=>column χ j z s) := by
  intro g z
  have h := column_effective χ j (HyperbolicQuotient.gamma0Projection q g) z s
  simpa only [HyperbolicQuotient.gamma0Projection_smul,EffectiveNebentypus.character_projection] using h

/-- Exact positive-height coordinate formula, with the original Fourier phase and hyperbolic density. -/
lemma pair_coordinates (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (s : ℂ) :
    AllCuspParabolicColumnPair.pair χ j n φ s=
      ∫y in Ioi (0:ℝ),∫x : ℝ in 0..1,
        conj (coordinateSeedPair n φ (fun z=>column χ j z s) x y) := by
  have h1 := compact_seed_unfold_cuspStrip χ n φ _ (automorphic χ j s) hφ
    (continuous_spatial_column χ j s) ha hs
  have h2 := (compact_seed_poincare_unfolding χ n φ _ (automorphic χ j s) hφ
    (continuous_spatial_column χ j s) ha hs).2
  have he := congrArg conj (h1.symm.trans h2)
  rw [←integral_conj,←integral_conj] at he
  simp only [seedPair,map_mul,conj_conj] at he
  rw [AllCuspParabolicColumnPair.pair,he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y=>by
    simp only [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),integral_conj])

lemma integrable_unfolded (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) (s : ℂ) :
    IntegrableOn (fun z=>conj (PoincareSeries.series χ n φ z)*column χ j z s)
      (HyperbolicQuotient.gamma0Domain q) := by
  have hi := (compact_seed_poincare_unfolding χ n φ _ (automorphic χ j s) hφ
    (continuous_spatial_column χ j s) ha hs).1
  have hc := Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
  change Integrable (fun z=>conj (PoincareSeries.series χ n φ z*conj (column χ j z s)))
    (volume.restrict (HyperbolicQuotient.gamma0Domain q)) at hc
  simpa only [map_mul,conj_conj,IntegrableOn] using hc

end DirichletWeylBound.AllCuspParabolicCoordinates
