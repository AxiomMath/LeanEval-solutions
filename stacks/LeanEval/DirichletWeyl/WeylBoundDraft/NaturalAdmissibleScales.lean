module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedNaturalDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalAdmissibleScales
open CoupledPoissonWeight UncutPrimalTerms WeightedNaturalDecay

/-- The two genuine natural AFE scale constraints, with the original d-square retained. -/
def Good (q : ℕ) (T η d : ℝ) (s : DyadicSeries.Scale) : Prop :=
  DyadicPoisson.scales s 0≤(q:ℝ)*T*(q:ℝ)^η ∧
    d^2*DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤(q:ℝ)^2*T^2*(q:ℝ)^η

/-- An actually supported rejected window forces a large natural transform variable. -/
lemma bad_ratio {q : ℕ} [NeZero q] {T d : ℝ} (hT : 0<T) (_hd : 0<d)
    (η : ℝ) (s : DyadicSeries.Scale) (n : Fin 3 → ℕ+)
    (hs : DyadicPoisson.value s (point n)≠0) (hbad : ¬Good q T η d s) :
    (q:ℝ)^η/4≤firstVariable q (point n)/T ∨
      (q:ℝ)^η/4≤secondVariable q d (point n)/T^2 := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hn (i : Fin 3) : 0<point n i := zero_lt_one.trans_le (point_one_le n i)
  have hsupp (i : Fin 3) : DyadicPoisson.scales s i≤2*point n i := by
    have := (DyadicPoisson.value_support s hs i).1
    linarith
  simp only [Good,not_and_or,not_le] at hbad
  rcases hbad with hbad|hbad
  · left
    apply (le_div_iff₀ hT).mpr
    unfold firstVariable
    apply (le_div_iff₀ hq).mpr
    nlinarith [hsupp 0,hn 0]
  · right
    have hmul : d^2*DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤
        4*d^2*point n 1*point n 2 := by
      calc
        _ ≤ d^2*(2*point n 1)*(2*point n 2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hsupp 1) (sq_nonneg d)) (hsupp 2)
            (DyadicPoisson.scales_pos s 2).le (mul_nonneg (sq_nonneg d) (by linarith [hn 1]))
        _ = _ := by ring
    apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
    unfold secondVariable
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    nlinarith

lemma extra_lower_of_bad (A : ℕ) {q : ℕ} [NeZero q] {T d : ℝ} (hT : 0<T) (hd : 0<d)
    (η : ℝ) (s : DyadicSeries.Scale) (n : Fin 3 → ℕ+)
    (hs : DyadicPoisson.value s (point n)≠0) (hbad : ¬Good q T η d s) :
    ((q:ℝ)^η/4)^A≤extra A q T d n := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hn : point n∈positive := fun i => zero_lt_one.trans_le (point_one_le n i)
  have hy₁ := firstVariable_pos (q:=q) hn
  have hy₂ := secondVariable_pos (q:=q) hd hn
  have h1 : 1≤(1+firstVariable q (point n)/T)^A := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have h2 : 1≤(1+secondVariable q d (point n)/T^2)^A := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rcases bad_ratio hT hd η s n hs hbad with h|h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : (q:ℝ)^η/4≤1+firstVariable q (point n)/T) A).trans
      (le_mul_of_one_le_right (by positivity) h2)
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : (q:ℝ)^η/4≤1+secondVariable q d (point n)/T^2) A).trans
      (le_mul_of_one_le_left (by positivity) h1)

/-- The good product bound drops d only using its actual positive-integer lower bound. -/
lemma good_product {q : ℕ} {T η d : ℝ} (hd : 1≤d) (s : DyadicSeries.Scale)
    (hs : Good q T η d s) :
    DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤(q:ℝ)^2*T^2*(q:ℝ)^η := by
  have hp := mul_pos (DyadicPoisson.scales_pos s 1) (DyadicPoisson.scales_pos s 2)
  have hd2 : 1≤d^2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hd2 hp.le
  exact (show DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤
    d^2*DyadicPoisson.scales s 1*DyadicPoisson.scales s 2 by nlinarith).trans hs.2

/-- Taking eta/2 here gives the single-eta volume allowance used in the finite block estimate. -/
lemma good_volume {q : ℕ} [NeZero q] {T η d : ℝ} (hT : 0≤T) (hd : 1≤d)
    (s : DyadicSeries.Scale) (hs : Good q T η d s) :
    DyadicPoisson.scales s 0*DyadicPoisson.scales s 1*DyadicPoisson.scales s 2≤
      (q:ℝ)^3*T^3*(q:ℝ)^(2*η) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  calc
    _ = DyadicPoisson.scales s 0*(DyadicPoisson.scales s 1*DyadicPoisson.scales s 2) := by ring
    _ ≤ ((q:ℝ)*T*(q:ℝ)^η)*((q:ℝ)^2*T^2*(q:ℝ)^η) :=
      mul_le_mul hs.1 (good_product hd s hs)
        (mul_nonneg (DyadicPoisson.scales_pos s 1).le (DyadicPoisson.scales_pos s 2).le) (by positivity)
    _ = _ := by rw [show 2*η=η+η by ring,Real.rpow_add hq];ring

end DirichletWeylBound.NaturalAdmissibleScales
