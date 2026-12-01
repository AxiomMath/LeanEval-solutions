module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalRamanujanGrowth
open Complex Real LocalGeometricSeries

/-- Before the conductor exponent, the finite prefix costs the precise p^(k(1-a)). -/
theorem front_weight_le {p : ℕ} (hp : 2 ≤ p) (k n : ℕ) (hn : n < k)
    {a : ℝ} (ha : a ≤ 1) :
    weight p k a n ≤ (p : ℝ)^((k : ℝ)*(1-a)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [weight,Nat.min_eq_right hn.le,← Real.rpow_natCast,← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p))
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn.le
  nlinarith

/-- Beyond the conductor exponent, the remaining genuine series is uniformly geometric. -/
theorem tail_weight_le {p : ℕ} (hp : 2 ≤ p) (k n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    weight p k a (n+k) ≤ (p : ℝ)^((k : ℝ)*(1-a))*((2 : ℝ)^(-a))^n := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have he : weight p k a (n+k) = (p : ℝ)^((k : ℝ)*(1-a))*((p : ℝ)^(-a))^n := by
    rw [weight,Nat.min_eq_left (by omega),← Real.rpow_natCast,← Real.rpow_add hp0,
      ← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0]
    congr 1
    push_cast
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by linarith)

/-- The precise conductor exponent holds uniformly even at the line a=1. -/
theorem weight_sum_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    {a : ℝ} (ha : 1/2 < a) (ha1 : a ≤ 1) :
    (∑' n : ℕ, weight p k a n) ≤ ((k : ℝ)+geometricConstant a)*(p : ℝ)^((k : ℝ)*(1-a)) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^(-a))
    (geometric_ratio_lt_one (by linarith : 0 < a))
  rw [← (summable_weight hp k ha).sum_add_tsum_nat_add k]
  have hfront : (∑ n ∈ Finset.range k, weight p k a n) ≤ (k : ℝ)*(p : ℝ)^((k : ℝ)*(1-a)) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range k, (p : ℝ)^((k : ℝ)*(1-a)) :=
        Finset.sum_le_sum (fun n hn => front_weight_le hp k n (Finset.mem_range.mp hn) ha1)
      _ = _ := by simp
  have htail : (∑' n : ℕ, weight p k a (n+k)) ≤ (p : ℝ)^((k : ℝ)*(1-a))*geometricConstant a := by
    calc
      _ ≤ ∑' n : ℕ, (p : ℝ)^((k : ℝ)*(1-a))*((2 : ℝ)^(-a))^n :=
        ((summable_nat_add_iff k).mpr (summable_weight hp k ha)).tsum_le_tsum
          (tail_weight_le hp k · (by linarith)) (hg.mul_left _)
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (geometric_ratio_lt_one (by linarith))]; rfl
  calc
    _ ≤ (k : ℝ)*(p : ℝ)^((k : ℝ)*(1-a))+(p : ℝ)^((k : ℝ)*(1-a))*geometricConstant a := add_le_add hfront htail
    _ = _ := by ring

/-- Genuine local Ramanujan series with arbitrary unit-bounded phases. -/
theorem norm_ramanujan_le {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k = 1 ∨ k = 2)
    (η : ℕ → ℂ) (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ)
    {a : ℝ} (ha : 1/2 < a) (ha1 : a ≤ 1) (hs : a ≤ s.re) :
    ‖LocalRamanujanSeries.series (p := p) k η s‖ ≤
      (2+geometricConstant a)*(p : ℝ)^((k : ℝ)*(1-a)) := by
  have ht := LocalRamanujanSeries.summable_norm_term (p := p) k hk η hη s (ha.trans_le hs)
  apply (norm_tsum_le_tsum_norm ht).trans
  calc
    _ ≤ ∑' n : ℕ, weight p k a n := ht.tsum_le_tsum
      (LocalRamanujanSeries.norm_term_le k hk η hη s hs)
      (summable_weight (Fact.out : p.Prime).two_le k ha)
    _ ≤ ((k : ℝ)+geometricConstant a)*(p : ℝ)^((k : ℝ)*(1-a)) :=
      weight_sum_le (Fact.out : p.Prime).two_le k ha ha1
    _ ≤ _ := by gcongr; rcases hk with rfl | rfl <;> norm_num

/-- Sharper unconditional principal local factor, with the exact exponent 2-a. -/
theorem norm_principal_le {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k = 1 ∨ k = 2)
    (χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) {a : ℝ} (ha : 1/2 < a) (ha1 : a ≤ 1) (hs : ∀ i, a ≤ (s i).re) :
    ‖LocalZ.series k 1 χ η s‖ ≤
      ((2+geometricConstant a)^3+(2+geometricConstant a))*(p : ℝ)^((k : ℝ)*(2-a)) := by
  let B := 2+geometricConstant a
  have hB : 0 ≤ B := by dsimp [B]; linarith [geometricConstant_pos (by linarith : 0 < a)]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcube : ((p : ℝ)^((k : ℝ)*(1-a)))^3 ≤ (p : ℝ)^((k : ℝ)*(2-a)) := by
    rw [← Real.rpow_mul_natCast hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    norm_num
    nlinarith [mul_nonneg hk0 (show 0 ≤ 2*a-1 by linarith)]
  have he : (p : ℝ)^k*(p : ℝ)^((k : ℝ)*(1-a)) = (p : ℝ)^((k : ℝ)*(2-a)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp0]
    congr 1
    ring
  calc
    _ ≤ (B*(p : ℝ)^((k : ℝ)*(1-a)))^3+(p : ℝ)^k*(B*(p : ℝ)^((k : ℝ)*(1-a))) :=
      LocalZPrincipal.norm_series_le k hk χ hχ η hη0 hη s (fun i => ha.trans_le (hs i))
        _ (by positivity) (fun i => norm_ramanujan_le k hk (η i) (hη i) (s i) ha ha1 (hs i))
    _ = B^3*((p : ℝ)^((k : ℝ)*(1-a)))^3+B*((p : ℝ)^k*(p : ℝ)^((k : ℝ)*(1-a))) := by rw [mul_pow]; ring
    _ ≤ B^3*(p : ℝ)^((k : ℝ)*(2-a))+B*(p : ℝ)^((k : ℝ)*(2-a)) := by rw [he]; gcongr
    _ = _ := by dsimp [B]; ring

end DirichletWeylBound.LocalRamanujanGrowth
