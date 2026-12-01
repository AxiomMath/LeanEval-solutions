module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualCoshOffstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialMomentWeight
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
namespace DirichletWeylBound.OffstationaryLattice
open TriplePhaseStationaryDyadic NormalizedMinusEstimate ActualCoshOffstationary

/-- A fixed absolutely summable majorant on the actual integer frequency lattice. -/
def weight (m : Fin 3 → ℤ) : ℝ := ∏ i, 1/(1+|(m i : ℝ)|)^2

lemma weight_pos (m : Fin 3 → ℤ) : 0<weight m := by
  apply Finset.prod_pos
  intro i _
  positivity

lemma summable_weight : Summable weight := by
  let w : ℤ → ℝ := fun k => 1/(1+|(k : ℝ)|)^2
  have hw : Summable w := PolynomialMomentWeight.summable_weight
  have hw0 : 0≤w := fun k => by dsimp [w]; positivity
  have hww := hw.mul_of_nonneg hw hw0 hw0
  have hwww := hw.mul_of_nonneg hww hw0 (fun x => mul_nonneg (hw0 x.1) (hw0 x.2))
  have hi : Function.Injective (fun m : Fin 3 → ℤ => (m 0,m 1,m 2)) := by
    intro m n h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    funext i
    fin_cases i <;> assumption
  change Summable (fun m : Fin 3 → ℤ => weight m)
  simpa only [Function.comp_def,weight,Fin.prod_univ_three,w,mul_assoc] using hwww.comp_injective hi

lemma frequencyScale_lower {n : DyadicSeries.Scale} (hH : 1≤heightScale n)
    (hN : ∀ i, 1≤DyadicPoisson.scales n i) (m : Fin 3 → ℤ) (i : Fin 3) :
    1+|(m i : ℝ)| ≤ frequencyScale n (fun j => (m j : ℝ)) := by
  have hi : |(m i : ℝ)| ≤ |(m i : ℝ)*DyadicPoisson.scales n i| := by
    rw [abs_mul,abs_of_pos (DyadicPoisson.scales_pos n i)]
    nlinarith [abs_nonneg (m i : ℝ),hN i]
  have hs := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => abs_nonneg ((m j : ℝ)*DyadicPoisson.scales n j)) (Finset.mem_univ i)
  unfold frequencyScale OffstationaryIntegral.frequencyScale frequencies
  linarith

lemma height_le_frequencyScale (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    heightScale n≤frequencyScale n m :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- Six powers pay for the genuine three-dimensional lattice summation. -/
lemma inverse_six_le_weight {n : DyadicSeries.Scale} (hH : 1≤heightScale n)
    (hN : ∀ i, 1≤DyadicPoisson.scales n i) (m : Fin 3 → ℤ) :
    1/(frequencyScale n (fun j => (m j : ℝ)))^6 ≤ weight m := by
  have hF := OffstationaryIntegral.frequencyScale_pos (heightScale_pos n) (frequencies n (fun j => (m j : ℝ)))
  have hb (i : Fin 3) : 1/(frequencyScale n (fun j => (m j : ℝ)))^2 ≤ 1/(1+|(m i : ℝ)|)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (frequencyScale_lower hH hN m i) 2
  have hp := Finset.prod_le_prod₀ (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) =>
    by positivity : ∀ i∈(Finset.univ : Finset (Fin 3)), 0≤1/(frequencyScale n (fun j => (m j : ℝ)))^2)
    (fun i _ => hb i)
  calc
    _ = ∏ _i : Fin 3, 1/(frequencyScale n (fun j => (m j : ℝ)))^2 := by
      simp only [Fin.prod_univ_three]
      ring
    _ ≤ weight m := hp

/-- Pointwise lattice majorant retaining every physical scale. -/
lemma decay_majorant (N : ℕ) {n : DyadicSeries.Scale} {c : ℝ} (hc : 0<c)
    (hH : 1≤heightScale n) (hN : ∀ i, 1≤DyadicPoisson.scales n i) (m : Fin 3 → ℤ) :
    (c/frequencyScale n (fun j => (m j : ℝ)))^(N+6) ≤
      (c/heightScale n)^N*c^6*weight m := by
  have hF := OffstationaryIntegral.frequencyScale_pos (heightScale_pos n) (frequencies n (fun j => (m j : ℝ)))
  have hratio : c/frequencyScale n (fun j => (m j : ℝ)) ≤ c/heightScale n :=
    div_le_div_of_nonneg_left hc.le (heightScale_pos n) (height_le_frequencyScale n _)
  rw [pow_add,div_pow _ _ 6]
  calc
    _ ≤ (c/heightScale n)^N*(c^6*weight m) := by
      apply mul_le_mul (pow_le_pow_left₀
        (by first | positivity | exact div_nonneg hc.le hF.le | exact (div_pos hc hF).le) hratio N) _ (by positivity) (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (inverse_six_le_weight hH hN m) (by positivity)
    _ = _ := by ring

/-- Actual offstationary part, not a replacement for the spectral remainder. -/
def term {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℤ) : ℂ := by
  classical
  exact if Offstationary s n (fun i => (m i : ℝ)) then signedFourier χ T d c s n (fun i => (m i : ℝ)) else 0

/-- Absolute convergence and an explicit infinite-lattice bound for the genuine signed main. -/
theorem exists_sum_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale),
      1≤T → 0<d → 0<c → s^2=1 → 1≤heightScale n → (∀ i, 1≤DyadicPoisson.scales n i) →
      Summable (fun m => ‖term χ T d c s n m‖) ∧
      (∑' m, ‖term χ T d c s n m‖) ≤
        C*heightScale n*T^2/Real.sqrt (argumentScale n c)*(c/heightScale n)^N*c^6 := by
  obtain ⟨C,hC,hCb⟩ := ActualCoshOffstationary.exists_bound (N+6)
  let W := ∑' m, weight m
  have hW : 0≤W := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨C*(W+1),by positivity,?_⟩
  intro q _ χ T d c s n hT hd hc hs hH hN
  have hH0 := heightScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  let B := C*heightScale n*T^2/Real.sqrt (argumentScale n c)*(c/heightScale n)^N*c^6
  have hB : 0≤B := by dsimp [B]; positivity
  have hb (m : Fin 3 → ℤ) : ‖term χ T d c s n m‖≤B*weight m := by
    unfold term
    split_ifs with hoff
    · apply (hCb χ T d c s n _ hT hd hc hs hoff).trans
      have h := mul_le_mul_of_nonneg_left (decay_majorant N hc hH hN m)
        (by positivity : 0≤C*heightScale n*T^2/Real.sqrt (argumentScale n c))
      exact h.trans_eq (by dsimp [B]; ring)
    · simp only [norm_zero]
      exact mul_nonneg hB (weight_pos m).le
  have hmajor : Summable (fun m => B*weight m) := summable_weight.mul_left B
  have hsum := hmajor.of_nonneg_of_le (fun m => norm_nonneg _) hb
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' m, B*weight m := hsum.tsum_le_tsum hb hmajor
    _ = B*W := summable_weight.tsum_mul_left B
    _ ≤ B*(W+1) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = _ := by dsimp [B]; ring

end DirichletWeylBound.OffstationaryLattice
