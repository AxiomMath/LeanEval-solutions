module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Conic proof: the formal derivative on `k'(X)` and its chain rule

`ratDeriv f = (num' · denom − num · denom') / denom²`. The only property needed beyond the Leibniz
rule is the chain rule along a ring automorphism of `k'(X)` that maps constants to constants:
`D (ψ f) = D (ψ X) · ψ (D f)`.
-/

@[expose] public noncomputable section

namespace KLOS.Conic

variable (K : Type*) [Field K]

/-- The formal derivative `d/dX` on `K(X)`, by the quotient rule on `num/denom`. -/
def ratDeriv (f : RatFunc K) : RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative f.num * f.denom
      - f.num * Polynomial.derivative f.denom)) /
    (algebraMap (Polynomial K) (RatFunc K) f.denom) ^ 2

variable {K}

/-- Generalized quotient rule: valid for any representation `p / q`, not only the reduced one. -/
lemma ratDeriv_div (p q : Polynomial K) (hq : q ≠ 0) :
    ratDeriv K (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative p * q - p * Polynomial.derivative q)
        / (algebraMap (Polynomial K) (RatFunc K) q) ^ 2 := by
  set f := algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q with hf
  have h : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).2 hf
  have h' := congrArg Polynomial.derivative h
  simp only [Polynomial.derivative_mul] at h'
  have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hq' : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hq
  have hd' : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd
  unfold ratDeriv
  rw [div_eq_div_iff (pow_ne_zero _ hd') (pow_ne_zero _ hq')]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  congr 1
  linear_combination (f.denom * q) * h' - (Polynomial.derivative f.denom * q
    + Polynomial.derivative q * f.denom) * h

lemma ratDeriv_algebraMap (p : Polynomial K) :
    ratDeriv K (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative p) := by
  have := ratDeriv_div (K := K) p 1 one_ne_zero
  simpa using this

/-- Every pair of rational functions has a common denominator. -/
private lemma exists_common (f g : RatFunc K) :
    ∃ (a b q : Polynomial K), q ≠ 0 ∧
      f = algebraMap _ _ a / algebraMap _ (RatFunc K) q ∧
      g = algebraMap _ _ b / algebraMap _ (RatFunc K) q := by
  refine ⟨f.num * g.denom, g.num * f.denom, f.denom * g.denom,
    mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), ?_, ?_⟩
  · have h1 : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (RatFunc.denom_ne_zero f)
    have h2 : algebraMap (Polynomial K) (RatFunc K) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (RatFunc.denom_ne_zero g)
    conv_lhs => rw [← RatFunc.num_div_denom f]
    simp only [map_mul]
    field_simp
  · have h1 : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (RatFunc.denom_ne_zero f)
    have h2 : algebraMap (Polynomial K) (RatFunc K) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (RatFunc.denom_ne_zero g)
    conv_lhs => rw [← RatFunc.num_div_denom g]
    simp only [map_mul]
    field_simp

lemma ratDeriv_add (f g : RatFunc K) : ratDeriv K (f + g) = ratDeriv K f + ratDeriv K g := by
  obtain ⟨a, b, q, hq, rfl, rfl⟩ := exists_common f g
  have hq' : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hq
  have e : algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) q +
      algebraMap (Polynomial K) (RatFunc K) b / algebraMap (Polynomial K) (RatFunc K) q =
      algebraMap (Polynomial K) (RatFunc K) (a + b) / algebraMap (Polynomial K) (RatFunc K) q := by
    rw [map_add, add_div]
  rw [e, ratDeriv_div _ _ hq, ratDeriv_div _ _ hq, ratDeriv_div _ _ hq, ← add_div]
  simp only [Polynomial.derivative_add, map_sub, map_add, map_mul]
  congr 1
  ring

lemma ratDeriv_mul (f g : RatFunc K) :
    ratDeriv K (f * g) = ratDeriv K f * g + f * ratDeriv K g := by
  obtain ⟨a, b, q, hq, rfl, rfl⟩ := exists_common f g
  have hq' : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hq
  have e : algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) q *
      (algebraMap (Polynomial K) (RatFunc K) b / algebraMap (Polynomial K) (RatFunc K) q) =
      algebraMap (Polynomial K) (RatFunc K) (a * b) /
        algebraMap (Polynomial K) (RatFunc K) (q * q) := by
    rw [map_mul, map_mul]; field_simp
  have hqq : q * q ≠ 0 := mul_ne_zero hq hq
  rw [e, ratDeriv_div _ _ hqq, ratDeriv_div _ _ hq, ratDeriv_div _ _ hq]
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp
  ring

lemma ratDeriv_C (c : K) : ratDeriv K (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ratDeriv_algebraMap]
  simp

lemma ratDeriv_X : ratDeriv K (RatFunc.X : RatFunc K) = 1 := by
  rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]
  simp

/-- In characteristic zero a rational function with zero derivative is constant. -/
lemma exists_C_eq_of_ratDeriv_eq_zero [CharZero K] {f : RatFunc K} (h : ratDeriv K f = 0) :
    ∃ c, f = RatFunc.C c := by
  have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hd' : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd
  have hcop := RatFunc.isCoprime_num_denom f
  have h0 : ratDeriv K f = ratDeriv K (algebraMap _ (RatFunc K) f.num /
      algebraMap _ (RatFunc K) f.denom) := by rw [RatFunc.num_div_denom]
  rw [h0, ratDeriv_div _ _ hd] at h
  have h1 : algebraMap (Polynomial K) (RatFunc K)
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hd'
  have h2 := (RatFunc.algebraMap_injective K) (h1.trans (map_zero _).symm)
  have h3 : Polynomial.derivative f.num * f.denom = f.num * Polynomial.derivative f.denom :=
    sub_eq_zero.1 h2
  have h4 : f.denom ∣ Polynomial.derivative f.denom := by
    have : f.denom ∣ f.num * Polynomial.derivative f.denom :=
      ⟨Polynomial.derivative f.num, by rw [← h3]; ring⟩
    exact (hcop.symm).dvd_of_dvd_mul_left this
  have h5 : Polynomial.derivative f.denom = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd h4 hne
    by_cases h0 : f.denom.natDegree = 0
    · rw [Polynomial.natDegree_eq_zero] at h0
      obtain ⟨c, hc⟩ := h0
      apply hne; rw [← hc]; simp
    · exact absurd hle (not_le.2 (Polynomial.natDegree_derivative_lt h0))
  have h6 : Polynomial.derivative f.num = 0 := by
    rw [h5, mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right hd
  have hn := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h6
  have hdd := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h5
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 hn
  obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.1 hdd
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom f, ← ha, ← hb, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]

/-- The chain rule on polynomials. -/
private lemma ratDeriv_ringEquiv_poly (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) (p : Polynomial K) :
    ratDeriv K (ψ (algebraMap _ (RatFunc K) p)) =
      ratDeriv K (ψ RatFunc.X) * ψ (algebraMap _ (RatFunc K) (Polynomial.derivative p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C, hψ, ratDeriv_C]
    simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, ratDeriv_add, hp, hq, mul_add]
  | monomial n a ih =>
    have e : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial K) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [e]
    generalize Polynomial.C a * Polynomial.X ^ n = q at ih ⊢
    simp only [map_mul, ratDeriv_mul, ih, RatFunc.algebraMap_X, Polynomial.derivative_mul,
      Polynomial.derivative_X, mul_one, map_add]
    ring

lemma ratDeriv_ringEquiv (ψ : RatFunc K ≃+* RatFunc K) (σ : K → K)
    (hψ : ∀ c, ψ (RatFunc.C c) = RatFunc.C (σ c)) (f : RatFunc K) :
    ratDeriv K (ψ f) = ratDeriv K (ψ RatFunc.X) * ψ (ratDeriv K f) := by
  have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hd' : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd
  set c := ratDeriv K (ψ RatFunc.X) with hc
  have hf : f * algebraMap _ (RatFunc K) f.denom = algebraMap _ (RatFunc K) f.num := by
    have := RatFunc.num_div_denom f
    rw [div_eq_iff hd'] at this
    exact this.symm
  have hDf : ratDeriv K f * algebraMap _ (RatFunc K) f.denom = algebraMap _ (RatFunc K) (Polynomial.derivative f.num) -
      f * algebraMap _ (RatFunc K) (Polynomial.derivative f.denom) := by
    have := congrArg (ratDeriv K) hf
    rw [ratDeriv_mul, ratDeriv_algebraMap, ratDeriv_algebraMap] at this
    linear_combination this
  have hψd : ψ (algebraMap _ (RatFunc K) f.denom) ≠ 0 := by simpa using hd'
  have E1 := ratDeriv_ringEquiv_poly ψ σ hψ f.num
  have E2 := ratDeriv_ringEquiv_poly ψ σ hψ f.denom
  have hf2 := congrArg (fun x => ratDeriv K (ψ x)) hf
  simp only [map_mul, ratDeriv_mul, E1, E2] at hf2
  have hDf2 := congrArg ψ hDf
  simp only [map_mul, map_sub] at hDf2
  apply mul_right_cancel₀ hψd
  linear_combination hf2 - c * hDf2

end KLOS.Conic

end
