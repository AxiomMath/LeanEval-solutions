module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.PID
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# HAS-L: auxiliary facts about the completion `K_v`

Blueprint node HAS (auxiliary). Valuation and approximation facts in `K_v`; main result `core`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain HeightOneSpectrum

variable (p : HeightOneSpectrum 𝓞)

/-- The completion `K_v` of `KK` at the place `p`. -/
abbrev Lv := HeightOneSpectrum.adicCompletion KK p

/-- The valuation of the completion agrees with `p.valuation` on `KK`. -/
theorem val_alg (k : KK) : Valued.v (algebraMap KK (Lv p) k) = p.valuation KK k := by
  exact valuedAdicCompletion_eq_valuation' p k

/-- A value `< 1` in `ℤᵐ⁰` is at most `exp(-1)`. -/
theorem val_lt_one_exp (t : WithZero (Multiplicative ℤ)) (h : t < 1) : t ≤ WithZero.exp (-1) := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, t = WithZero.exp n := ⟨WithZero.log t, (WithZero.exp_log h0).symm⟩
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

/-- Elements of `K_v` of valuation at most `1` are approximated by elements of `𝓞` up to valuation `< 1`. -/
theorem approx (w : Lv p) (hw : Valued.v w ≤ 1) :
    ∃ r : 𝓞, Valued.v (w - algebraMap KK (Lv p) (r : KK)) < 1 := by
  have hd := denseRange_algebraMap KK p
  have hmem : w ∈ closure (Set.range (algebraMap KK (Lv p))) := hd w
  have hnhds : {y : Lv p | Valued.v (y - w) < 1} ∈ nhds w := by
    rw [Valued.mem_nhds]; exact ⟨1, fun y hy => by simpa using hy⟩
  obtain ⟨_, hy, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hmem _ hnhds
  have hk1 : Valued.v (algebraMap KK (Lv p) k) ≤ 1 := by
    have : algebraMap KK (Lv p) k = (algebraMap KK (Lv p) k - w) + w := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy.le hw)
  rw [val_alg] at hk1
  have hkm : k ∈ HeightOneSpectrum.valuationSubringAtPrime KK p := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact hk1
  obtain ⟨n, s, hs, hks⟩ := hkm
  have hs' : s ∉ p.asIdeal := hs
  obtain ⟨t, i, hi, hti⟩ := Ideal.IsMaximal.exists_inv p.isMaximal hs'
  refine ⟨n * t, ?_⟩
  have hs0 : algebraMap 𝓞 KK s ≠ 0 := by
    intro h0
    apply hs'
    have : s = 0 := (map_eq_zero_iff _ (IsFractionRing.injective 𝓞 KK)).1 h0
    simp [this]
  have key : algebraMap KK (Lv p) k - algebraMap KK (Lv p) ((n * t : 𝓞) : KK)
      = algebraMap KK (Lv p) (algebraMap 𝓞 KK n * (algebraMap 𝓞 KK s)⁻¹ * algebraMap 𝓞 KK i) := by
    rw [← map_sub]
    congr 1
    have : (i : 𝓞) = 1 - t * s := by rw [← hti]; ring
    rw [hks, this]
    simp only [map_sub, map_one, map_mul]
    field_simp
  have h1 : Valued.v (algebraMap KK (Lv p) k - algebraMap KK (Lv p) ((n * t : 𝓞) : KK)) < 1 := by
    rw [key, val_alg, map_mul, map_mul, map_inv₀]
    have hsv : p.valuation KK (algebraMap 𝓞 KK s) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := KK) p).2 hs'
    rw [hsv, inv_one, mul_one]
    have hiv := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := KK) p i).2 hi
    calc _ ≤ 1 * p.valuation KK (algebraMap 𝓞 KK i) :=
          mul_le_mul_left (HeightOneSpectrum.valuation_le_one (K := KK) p n) _
      _ < 1 := by simpa using hiv
  have : w - algebraMap KK (Lv p) ((n * t : 𝓞) : KK) =
      -(algebraMap KK (Lv p) k - w) + (algebraMap KK (Lv p) k - algebraMap KK (Lv p) ((n * t : 𝓞) : KK)) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h1)
  rw [Valuation.map_neg]; exact hy

/-- A squarefree nonzero `b` has valuation greater than `exp(-2)` at `p`. -/
theorem not_val_le_sq (b : 𝓞) (hb0 : b ≠ 0) (hb : Squarefree b) :
    ¬ p.valuation KK (algebraMap 𝓞 KK b) ≤ WithZero.exp (-2) := by
  intro h
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h
  have h2 := (HeightOneSpectrum.intValuation_le_pow_iff_dvd p b 2).1 (by simpa using h)
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal p.asIdeal).principal
  have hqp : p.asIdeal = Ideal.span {q} := hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact p.ne_bot (by rw [hqp]; simp)
  have hqprime : Prime q :=
    (Ideal.span_singleton_prime hq0).1 (hqp ▸ p.isPrime)
  rw [hqp, Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton] at h2
  exact hqprime.not_unit (hb q (by rw [← sq]; exact h2))

/-- The embedding `𝓞 → K_v`. -/
noncomputable def ι : 𝓞 →+* Lv p := (algebraMap KK (Lv p)).comp (algebraMap 𝓞 KK)

/-- The valuation of `ι p r` equals the `p`-adic valuation of `r` in `KK`. -/
theorem val_ι (r : 𝓞) : Valued.v (ι p r) = p.valuation KK (algebraMap 𝓞 KK r) := val_alg p _

/-- Elements of `𝓞` have valuation at most `1` in `K_v`. -/
theorem val_ι_le (r : 𝓞) : Valued.v (ι p r) ≤ 1 := by
  rw [val_ι]; exact HeightOneSpectrum.valuation_le_one (K := KK) p r

/-- `ι p r` has valuation `< 1` iff `r ∈ p`. -/
theorem val_ι_lt (r : 𝓞) : Valued.v (ι p r) < 1 ↔ r ∈ p.asIdeal := by
  rw [val_ι]; exact HeightOneSpectrum.valuation_lt_one_iff_mem (K := KK) p r

/-- `ι p r` has valuation `1` iff `r ∉ p`. -/
theorem val_ι_eq_one (r : 𝓞) : Valued.v (ι p r) = 1 ↔ r ∉ p.asIdeal := by
  rw [val_ι]; exact HeightOneSpectrum.valuation_eq_one_iff_notMem (K := KK) p

/-- Version of `approx` using the embedding `ι p`. -/
theorem approx' (w : Lv p) (hw : Valued.v w ≤ 1) :
    ∃ r : 𝓞, Valued.v (w - ι p r) < 1 := approx p w hw

/-- Squares of nearby integral elements are nearby: `u ≡ r` implies `u² ≡ r²` modulo valuation `< 1`. -/
theorem sq_close (u r : Lv p) (hu : Valued.v u ≤ 1) (hr : Valued.v r ≤ 1)
    (h : Valued.v (u - r) < 1) : Valued.v (u ^ 2 - r ^ 2) < 1 := by
  have : u ^ 2 - r ^ 2 = (u - r) * (u + r) := by ring
  rw [this, map_mul]
  have h2 : Valued.v (u + r) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hu hr)
  calc _ ≤ Valued.v (u - r) * 1 := mul_le_mul_right h2 _
    _ < 1 := by simpa using h

/-- Scaling to a primitive integral solution. -/
theorem normalize (x y z : Lv p) (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ c : Lv p, c ≠ 0 ∧ Valued.v (c * x) ≤ 1 ∧ Valued.v (c * y) ≤ 1 ∧ Valued.v (c * z) ≤ 1 ∧
      (Valued.v (c * x) = 1 ∨ Valued.v (c * y) = 1 ∨ Valued.v (c * z) = 1) := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer KK p
  set M := max (max (Valued.v x) (Valued.v y)) (Valued.v z) with hM
  have hM0 : M ≠ 0 := by
    rcases hnz with h | h | h
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h))
        ((le_max_left _ _).trans (le_max_left _ _)))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h))
        ((le_max_right _ _).trans (le_max_left _ _)))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h)) (le_max_right _ _))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, M = WithZero.exp m := ⟨WithZero.log M, (WithZero.exp_log hM0).symm⟩
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ
    exact absurd hπ.symm WithZero.exp_ne_zero
  have hcv : Valued.v (algebraMap KK (Lv p) (π ^ m)) = WithZero.exp (-m) := by
    rw [val_alg, map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  have hc0 : algebraMap KK (Lv p) (π ^ m) ≠ 0 := by
    intro h; rw [h] at hcv; simp at hcv
    exact absurd hcv.symm WithZero.exp_ne_zero
  have key : ∀ w : Lv p, Valued.v w ≤ M →
      Valued.v (algebraMap KK (Lv p) (π ^ m) * w) ≤ 1 := by
    intro w hw
    rw [map_mul, hcv]
    calc _ ≤ WithZero.exp (-m) * M := mul_le_mul_right hw _
      _ = 1 := by rw [hm, ← WithZero.exp_add]; simp
  refine ⟨algebraMap KK (Lv p) (π ^ m), hc0, key x ((le_max_left _ _).trans (le_max_left _ _)),
    key y ((le_max_right _ _).trans (le_max_left _ _)), key z (le_max_right _ _), ?_⟩
  have hone : ∀ w : Lv p, Valued.v w = M → Valued.v (algebraMap KK (Lv p) (π ^ m) * w) = 1 := by
    intro w hw
    rw [map_mul, hcv, hw, hm, ← WithZero.exp_add]; simp
  rcases max_choice (max (Valued.v x) (Valued.v y)) (Valued.v z) with h | h
  · rcases max_choice (Valued.v x) (Valued.v y) with h' | h'
    · exact Or.inl (hone x (by rw [hM, h, h']))
    · exact Or.inr (Or.inl (hone y (by rw [hM, h, h'])))
  · exact Or.inr (Or.inr (hone z (by rw [hM, h])))

/-- Core local lemma: a nontrivial local solution of `a x² + b y² = z²` with `b` squarefree and `b ∈ p` makes `a` a square modulo `p`. -/
theorem core (a b : 𝓞) (hb0 : b ≠ 0) (hb : Squarefree b) (hbp : b ∈ p.asIdeal)
    (x y z : Lv p) (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (heq : ι p a * x ^ 2 + ι p b * y ^ 2 = z ^ 2) :
    ∃ x₀ : 𝓞, a - x₀ ^ 2 ∈ p.asIdeal := by
  obtain ⟨c, hc0, hx1, hy1, hz1, hone⟩ := normalize p x y z hnz
  have heq' : ι p a * (c * x) ^ 2 + ι p b * (c * y) ^ 2 = (c * z) ^ 2 := by
    linear_combination c ^ 2 * heq
  generalize c * x = X at *
  generalize c * y = Y at *
  generalize c * z = Z at *
  obtain ⟨rx, hrx⟩ := approx' p X hx1
  obtain ⟨ry, hry⟩ := approx' p Y hy1
  obtain ⟨rz, hrz⟩ := approx' p Z hz1
  have hlt : ∀ r : 𝓞, ∀ W : Lv p, Valued.v W ≤ 1 → Valued.v (W - ι p r) < 1 →
      Valued.v (W ^ 2 - ι p r ^ 2) < 1 := fun r W hW h => sq_close p W _ hW (val_ι_le p r) h
  have hbv : Valued.v (ι p b) < 1 := (val_ι_lt p b).2 hbp
  -- the congruence `a rx² + b ry² - rz² ∈ p`
  have hE : a * rx ^ 2 + b * ry ^ 2 - rz ^ 2 ∈ p.asIdeal := by
    rw [← val_ι_lt]
    have e : ι p (a * rx ^ 2 + b * ry ^ 2 - rz ^ 2) =
        -(ι p a * (X ^ 2 - ι p rx ^ 2)) - ι p b * (Y ^ 2 - ι p ry ^ 2) + (Z ^ 2 - ι p rz ^ 2) := by
      simp only [map_sub, map_add, map_mul, map_pow]
      linear_combination heq'
    rw [e]
    have t1 : Valued.v (ι p a * (X ^ 2 - ι p rx ^ 2)) < 1 := by
      rw [map_mul]
      calc _ ≤ 1 * Valued.v (X ^ 2 - ι p rx ^ 2) := mul_le_mul' (val_ι_le p a) le_rfl
        _ < 1 := by simpa using hlt rx X hx1 hrx
    have t2 : Valued.v (ι p b * (Y ^ 2 - ι p ry ^ 2)) < 1 := by
      rw [map_mul]
      calc _ ≤ 1 * Valued.v (Y ^ 2 - ι p ry ^ 2) := mul_le_mul' (val_ι_le p b) le_rfl
        _ < 1 := by simpa using hlt ry Y hy1 hry
    have t3 := hlt rz Z hz1 hrz
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt ?_ t2)) t3)
    rw [Valuation.map_neg]; exact t1
  by_cases hx : rx ∈ p.asIdeal
  · exfalso
    have hz : rz ∈ p.asIdeal := by
      have : rz ^ 2 ∈ p.asIdeal := by
        have : rz ^ 2 = a * rx ^ 2 + b * ry ^ 2 - (a * rx ^ 2 + b * ry ^ 2 - rz ^ 2) := by ring
        rw [this]
        refine p.asIdeal.sub_mem (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ ?_)
          (p.asIdeal.mul_mem_right _ hbp)) hE
        exact p.asIdeal.pow_mem_of_mem hx 2 (by norm_num)
      exact p.isPrime.mem_of_pow_mem 2 this
    have hXlt : Valued.v X < 1 := by
      have : X = (X - ι p rx) + ι p rx := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hrx ((val_ι_lt p rx).2 hx))
    have hZlt : Valued.v Z < 1 := by
      have : Z = (Z - ι p rz) + ι p rz := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hrz ((val_ι_lt p rz).2 hz))
    have hY : Valued.v Y = 1 := by
      rcases hone with h | h | h
      · exact absurd h hXlt.ne
      · exact h
      · exact absurd h hZlt.ne
    have hX2 := val_lt_one_exp _ hXlt
    have hZ2 := val_lt_one_exp _ hZlt
    have hbY : ι p b * Y ^ 2 = Z ^ 2 - ι p a * X ^ 2 := by linear_combination heq'
    have hle : Valued.v (ι p b * Y ^ 2) ≤ WithZero.exp (-2) := by
      rw [hbY]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_pow]
        calc _ ≤ WithZero.exp (-1) ^ 2 := pow_le_pow_left' hZ2 2
          _ = WithZero.exp (-2) := by rw [← WithZero.exp_nsmul]; norm_num
      · rw [map_mul, map_pow]
        calc _ ≤ 1 * WithZero.exp (-1) ^ 2 :=
              mul_le_mul (val_ι_le p a) (pow_le_pow_left' hX2 2) (zero_le') zero_le'
          _ = WithZero.exp (-2) := by rw [one_mul, ← WithZero.exp_nsmul]; norm_num
    rw [map_mul, map_pow, hY, one_pow, mul_one, val_ι] at hle
    exact not_val_le_sq p b hb0 hb hle
  · obtain ⟨s, i, hi, hsi⟩ := Ideal.IsMaximal.exists_inv p.isMaximal hx
    refine ⟨rz * s, ?_⟩
    have e : a - (rz * s) ^ 2 = a * (i * (1 + rx * s)) + s ^ 2 * (a * rx ^ 2 + b * ry ^ 2 - rz ^ 2)
        - s ^ 2 * (b * ry ^ 2) := by
      have : i = 1 - s * rx := by rw [← hsi]; ring
      subst this; ring
    rw [e]
    exact p.asIdeal.sub_mem (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ hi))
      (p.asIdeal.mul_mem_left _ hE)) (p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ hbp))

end AbsoluteProfiniteRigidity.Submission.D1