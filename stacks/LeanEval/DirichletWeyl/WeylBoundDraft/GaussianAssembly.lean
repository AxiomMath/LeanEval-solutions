module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentBasics
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.Interval.Set.Group

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open MeasureTheory Set

/-- Unit-interval integral bounds give an integrable Gaussian convolution when their
Gaussian-weighted majorants are summable. -/
theorem gaussian_integrable_of_unit_bounds {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ u, 0 ≤ f u) (t : ℝ) (b : ℤ → ℝ)
    (hb : ∀ n : ℤ, (∫ u in (n : ℝ)..(n : ℝ) + 1, f u) ≤ b n)
    (hs : Summable (fun n : ℤ => Real.exp 1 *
      Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) * b n)) :
    Integrable (fun u : ℝ => Real.exp (-(u - t) ^ 2) * f u) ∧
    (∫ u : ℝ, Real.exp (-(u - t) ^ 2) * f u) ≤
      ∑' n : ℤ, Real.exp 1 * Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) * b n := by
  let g : ℝ → ℝ := fun u => Real.exp (-(u - t) ^ 2) * f u
  have hg : Continuous g := by
    exact (Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 2).neg).mul hf
  have hg0 (u : ℝ) : 0 ≤ g u := mul_nonneg (Real.exp_nonneg _) (hf0 u)
  have hlocal (n : ℤ) : IntervalIntegrable g volume (n : ℝ) ((n : ℝ) + 1) :=
    hg.intervalIntegrable _ _
  have hbound (n : ℤ) : (∫ u in (n : ℝ)..(n : ℝ) + 1, g u) ≤
      Real.exp 1 * Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) * b n := by
    calc
      (∫ u in (n : ℝ)..(n : ℝ) + 1, g u) ≤
          ∫ u in (n : ℝ)..(n : ℝ) + 1,
            (Real.exp 1 * Real.exp (-((|(n : ℝ) - t| - 1) ^ 2))) * f u := by
        apply intervalIntegral.integral_mono_on (by linarith) (hlocal n)
          ((hf.const_mul _).intervalIntegrable _ _)
        intro u hu
        exact mul_le_mul_of_nonneg_right
          (gaussian_le_displaced_kernel_of_mem_unit_interval n u t hu.1 hu.2) (hf0 u)
      _ = (Real.exp 1 * Real.exp (-((|(n : ℝ) - t| - 1) ^ 2))) *
          (∫ u in (n : ℝ)..(n : ℝ) + 1, f u) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb n) (by positivity)
  have hsum : Summable (fun n : ℤ => ∫ u in (n : ℝ)..(n : ℝ) + 1, g u) :=
    hs.of_nonneg_of_le
      (fun n => intervalIntegral.integral_nonneg_of_forall (by linarith) hg0) hbound
  have hconv (n : ℤ) : (∫ u in (n : ℝ)..(n : ℝ) + 1, g u) =
      ∫ u in Ioc (n : ℝ) ((n : ℝ) + 1), g u :=
    intervalIntegral.integral_of_le (by linarith)
  have hnorm : Summable (fun n : ℤ => ∫ u in Ioc (n : ℝ) ((n : ℝ) + 1), ‖g u‖) := by
    simp_rw [Real.norm_of_nonneg (hg0 _)]
    simpa only [hconv] using hsum
  have hgi : Integrable g := by
    have hi := integrableOn_iUnion_of_summable_integral_norm (fun n : ℤ => (hlocal n).1) hnorm
    simpa only [iUnion_Ioc_intCast, integrableOn_univ] using hi
  have heq : (∫ u : ℝ, g u) = ∑' n : ℤ, ∫ u in (n : ℝ)..(n : ℝ) + 1, g u := by
    have hi : IntegrableOn g (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) := by
      simpa only [iUnion_Ioc_intCast, integrableOn_univ] using hgi
    have he := integral_iUnion (fun n : ℤ => measurableSet_Ioc)
      (by simpa using Set.pairwise_disjoint_Ioc_add_intCast (0 : ℝ)) hi
    simpa only [iUnion_Ioc_intCast, setIntegral_univ, hconv] using he
  exact ⟨hgi, heq.trans_le (hsum.tsum_le_tsum hbound hs)⟩

/-- Polynomial unit-interval bounds imply a uniform polynomial bound for the Gaussian integral. -/
theorem gaussian_integral_bound_of_polynomial_unit_bounds (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ), Continuous f → (∀ u, 0 ≤ f u) →
      ∀ A D : ℝ, 0 ≤ A → 0 ≤ D →
      (∀ n : ℤ, (∫ u in (n : ℝ)..(n : ℝ) + 1, f u) ≤
        A * (1 + |(n : ℝ)|) ^ a + D) → ∀ t : ℝ,
      Integrable (fun u : ℝ => Real.exp (-(u - t) ^ 2) * f u) ∧
      (∫ u : ℝ, Real.exp (-(u - t) ^ 2) * f u) ≤ C * (A * (1 + |t|) ^ a + D) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := gaussian_lattice_moment_bound a ha
  obtain ⟨C₀, hC₀, hb₀⟩ := gaussian_lattice_moment_bound 0 le_rfl
  refine ⟨Real.exp 1 * max C₁ C₀, by positivity, ?_⟩
  intro f hf hf0 A D hA hD hbound t
  obtain ⟨hs₁, ht₁⟩ := hb₁ t
  obtain ⟨hs₀, ht₀⟩ := hb₀ t
  simp only [Real.rpow_zero, mul_one] at hs₀ ht₀
  let k : ℤ → ℝ := fun n => Real.exp (-((|(n : ℝ) - t| - 1) ^ 2))
  have hs : Summable (fun n : ℤ => Real.exp 1 * k n *
      (A * (1 + |(n : ℝ)|) ^ a + D)) := by
    refine (((hs₁.mul_left A).add (hs₀.mul_left D)).mul_left (Real.exp 1)).congr ?_
    intro n
    dsimp [k]
    ring
  obtain ⟨hgi, hgb⟩ := gaussian_integrable_of_unit_bounds hf hf0 t
    (fun n => A * (1 + |(n : ℝ)|) ^ a + D) hbound hs
  refine ⟨hgi, hgb.trans ?_⟩
  calc
    (∑' n : ℤ, Real.exp 1 * k n * (A * (1 + |(n : ℝ)|) ^ a + D)) =
        ∑' n : ℤ, Real.exp 1 * (A * (k n * (1 + |(n : ℝ)|) ^ a) + D * k n) := by
      apply tsum_congr
      intro n
      ring
    _ = Real.exp 1 * (A * (∑' n : ℤ, k n * (1 + |(n : ℝ)|) ^ a) +
        D * (∑' n : ℤ, k n)) := by
      rw [tsum_mul_left, (hs₁.mul_left A).tsum_add (hs₀.mul_left D),
        tsum_mul_left, tsum_mul_left]
    _ ≤ Real.exp 1 * (A * (C₁ * (1 + |t|) ^ a) + D * C₀) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ht₁ hA)
          (mul_le_mul_of_nonneg_left ht₀ hD)) (Real.exp_nonneg _)
    _ ≤ (Real.exp 1 * max C₁ C₀) * (A * (1 + |t|) ^ a + D) := by
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left C₁ C₀)
        (show 0 ≤ A * (1 + |t|) ^ a by positivity)
      have h₀ := mul_le_mul_of_nonneg_left (le_max_right C₁ C₀) hD
      calc
        _ = Real.exp 1 * ((A * (1 + |t|) ^ a) * C₁ + D * C₀) := by ring
        _ ≤ Real.exp 1 * ((A * (1 + |t|) ^ a) * max C₁ C₀ + D * max C₁ C₀) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) (Real.exp_nonneg 1)
        _ = _ := by ring

/-- The global and short weighted sixth moments imply the Gaussian moment interface,
including genuine integrability of the Gaussian integrand. -/
theorem gaussianMomentBound_of_global_and_short
    (hglobal : WeightedGlobalMomentBound) (hshort : WeightedShortMomentBound) :
    GaussianMomentBound := by
  obtain ⟨B, hB, hglobalB⟩ := hglobal
  refine ⟨B, by linarith, ?_⟩
  intro η hη δ hδ
  obtain ⟨A₀, hA₀, hglobalA⟩ := hglobalB η hη
  obtain ⟨A₁, hA₁, K, hK, hshortA⟩ := hshort η hη δ hδ
  obtain ⟨C, hC, hconv⟩ := gaussian_integral_bound_of_polynomial_unit_bounds
    (1 + η) (by linarith)
  let E := max A₁ (A₀ * (K + 2) ^ B)
  have hE : 0 ≤ E := hA₁.trans (le_max_left _ _)
  refine ⟨1 + C * E, by positivity, ?_⟩
  intro q hq inst χ hχ hχ1 t
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqδ : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hq1 hδ.le
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    apply hχ1
    simpa using congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
  have hunit (n : ℤ) :
      (∫ u in (n : ℝ)..(n : ℝ) + 1, weightedSixth q χ u) ≤
        (A₁ * (q : ℝ) ^ (1 + η)) * (1 + |(n : ℝ)|) ^ (1 + η) +
          (A₀ * (K + 2) ^ B * (q : ℝ) ^ (1 + η) * (q : ℝ) ^ (δ * B)) := by
    by_cases hpos : K * (q : ℝ) ^ δ ≤ (n : ℝ)
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
      have hnle : (n : ℝ) ≤ 1 + |(n : ℝ)| := by linarith [le_abs_self (n : ℝ)]
      have hb := (hshortA q hq χ hχ hχ1 n hpos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0 hnle (by linarith))
          (show 0 ≤ A₁ * (q : ℝ) ^ (1 + η) by positivity))
      exact hb.trans (le_add_of_nonneg_right (by positivity))
    · by_cases hneg : K * (q : ℝ) ^ δ ≤ -(n : ℝ) - 1
      · have hn0 : (0 : ℝ) ≤ -(n : ℝ) - 1 := by nlinarith
        have hnle : -(n : ℝ) - 1 ≤ 1 + |(n : ℝ)| := by
          linarith [neg_le_abs (n : ℝ)]
        have heq : (∫ u in (n : ℝ)..(n : ℝ) + 1, weightedSixth q χ u) =
            ∫ u in (-(n : ℝ) - 1)..(-(n : ℝ) - 1) + 1, weightedSixth q χ⁻¹ u := by
          convert negative_interval_weightedSixth χ (-(n : ℝ) - 1) (-(n : ℝ)) using 1 <;>
            congr 1 <;> ring
        rw [heq]
        have hb := (hshortA q hq χ⁻¹ hχ.inv hχinv1 (-(n : ℝ) - 1) hneg).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0 hnle (by linarith))
            (show 0 ≤ A₁ * (q : ℝ) ^ (1 + η) by positivity))
        exact hb.trans (le_add_of_nonneg_right (by positivity))
      · let T := (K + 2) * (q : ℝ) ^ δ
        have hT1 : 1 ≤ T := by dsimp [T]; nlinarith
        have hnl : -T ≤ (n : ℝ) := by dsimp [T]; nlinarith
        have hnr : (n : ℝ) + 1 ≤ T := by dsimp [T]; nlinarith
        have hlocal := intervalIntegral.integral_mono_interval hnl
          (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) hnr
          (Filter.Eventually.of_forall (weightedSixth_nonneg χ))
          (intervalIntegrable_weightedSixth χ (-T) T)
        have hpow : T ^ B = (K + 2) ^ B * (q : ℝ) ^ (δ * B) := by
          dsimp [T]
          rw [Real.mul_rpow (by linarith : 0 ≤ K + 2) (Real.rpow_nonneg hq0 _),
            ← Real.rpow_mul hq0]
        have hb := hlocal.trans (hglobalA q hq χ hχ hχ1 T hT1)
        rw [hpow] at hb
        calc
          (∫ u in (n : ℝ)..(n : ℝ) + 1, weightedSixth q χ u) ≤
              A₀ * (q : ℝ) ^ (1 + η) * ((K + 2) ^ B * (q : ℝ) ^ (δ * B)) := hb
          _ = A₀ * (K + 2) ^ B * (q : ℝ) ^ (1 + η) * (q : ℝ) ^ (δ * B) := by ring
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
  obtain ⟨hgi, hgb⟩ := hconv (weightedSixth q χ) (continuous_weightedSixth χ)
    (weightedSixth_nonneg χ) (A₁ * (q : ℝ) ^ (1 + η))
    (A₀ * (K + 2) ^ B * (q : ℝ) ^ (1 + η) * (q : ℝ) ^ (δ * B))
    (by positivity) (by positivity) hunit t
  refine ⟨hgi, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left A₁ (A₀ * (K + 2) ^ B))
    (show 0 ≤ (q : ℝ) ^ (1 + η) * (1 + |t|) ^ (1 + η) by positivity)
  have h₀ := mul_le_mul_of_nonneg_right (le_max_right A₁ (A₀ * (K + 2) ^ B))
    (show 0 ≤ (q : ℝ) ^ (1 + η) * (q : ℝ) ^ (δ * B) by positivity)
  have hcombined :
      C * ((A₁ * (q : ℝ) ^ (1 + η)) * (1 + |t|) ^ (1 + η) +
        A₀ * (K + 2) ^ B * (q : ℝ) ^ (1 + η) * (q : ℝ) ^ (δ * B)) ≤
      C * E * (q : ℝ) ^ (1 + η) *
        ((1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B)) := by
    dsimp only [E]
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) hC) (le_of_eq ?_)) <;> ring
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ (1 + η) := Real.one_le_rpow hq1 (by linarith)
  have hH : (1 : ℝ) ≤ (1 + |t|) ^ (1 + η) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by linarith)
  have hbase : (1 : ℝ) ≤ (q : ℝ) ^ (1 + η) *
      ((1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B)) := by
    have hsum : (1 : ℝ) ≤ (1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B) := by
      linarith [Real.rpow_nonneg hq0 (δ * B)]
    exact hQ.trans (le_mul_of_one_le_right (by positivity) hsum)
  change 1 + (∫ u : ℝ, Real.exp (-(u - t) ^ 2) * weightedSixth q χ u) ≤ _
  calc
    _ ≤ 1 + C * E * (q : ℝ) ^ (1 + η) *
        ((1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B)) :=
      add_le_add le_rfl (hgb.trans hcombined)
    _ ≤ (1 + C * E) * (q : ℝ) ^ (1 + η) *
        ((1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B)) := by nlinarith

end DirichletWeylBound
