module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.PLDef
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Field
public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Frev

/-!
Soundness of the `F9` polynomial lists: `toPoly` into `K[X]`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] [CharP K 3] (θ : K) (hθ : θ ^ 2 = θ + 1)

/-- the polynomial with the given `F9`-coefficients, evaluated into `K` -/
@[expose] noncomputable def toPoly (l : PL) : K[X] :=
  l.foldr (fun c acc => C (F9.ev θ hθ c) + X * acc) 0

theorem toPoly_nil : toPoly θ hθ [] = 0 := rfl

theorem toPoly_cons (c : F9) (l : PL) :
    toPoly θ hθ (c :: l) = C (F9.ev θ hθ c) + X * toPoly θ hθ l := rfl

theorem coeff_toPoly (l : PL) (i : ℕ) : (toPoly θ hθ l).coeff i = F9.ev θ hθ (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp [toPoly_nil]
  | cons c l ih =>
    rw [toPoly_cons]
    rcases i with _ | i
    · simp
    · simp [coeff_X_mul, ih]

theorem getD_padd (a b : PL) (i : ℕ) : (padd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [padd]
  | cons x a ih =>
    cases b with
    | nil => simp [padd]
    | cons y b =>
      rcases i with _ | i
      · simp [padd]
      · simpa [padd] using ih b i

theorem getD_pscal (c : F9) (l : PL) (i : ℕ) : (pscal c l).getD i 0 = c * l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [pscal]
  | cons x l ih =>
    rcases i with _ | i
    · simp [pscal]
    · simpa [pscal] using ih i

theorem toPoly_padd (a b : PL) : toPoly θ hθ (padd a b) = toPoly θ hθ a + toPoly θ hθ b := by
  ext i
  rw [coeff_toPoly, coeff_add, coeff_toPoly, coeff_toPoly, getD_padd, map_add]

theorem toPoly_pscal (c : F9) (l : PL) : toPoly θ hθ (pscal c l) = C (F9.ev θ hθ c) * toPoly θ hθ l := by
  ext i
  rw [coeff_toPoly, coeff_C_mul, coeff_toPoly, getD_pscal, map_mul]

theorem toPoly_pmul (a b : PL) : toPoly θ hθ (pmul a b) = toPoly θ hθ a * toPoly θ hθ b := by
  induction a with
  | nil => simp [pmul, toPoly_nil]
  | cons x a ih =>
    rw [pmul, toPoly_padd, toPoly_pscal, toPoly_cons, toPoly_cons, ih]
    simp only [map_zero, C_0, zero_add]
    ring

theorem toPoly_peq {a b : PL} (h : peq a b) : toPoly θ hθ a = toPoly θ hθ b := by
  ext i
  rw [coeff_toPoly, coeff_toPoly]
  by_cases hi : i < max a.length b.length
  · rw [h i hi]
  · push Not at hi
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem coprime_of_pbez {a f b g : PL} (h : pbez a f b g) :
    IsCoprime (toPoly θ hθ f) (toPoly θ hθ g) := by
  refine ⟨toPoly θ hθ a, toPoly θ hθ b, ?_⟩
  rw [← toPoly_pmul, ← toPoly_pmul, ← toPoly_padd]
  have := toPoly_peq θ hθ h
  rw [this]
  simp [toPoly_cons, toPoly_nil]

theorem getD_pfrob (l : PL) (i : ℕ) : (pfrob l).getD i 0 = (l.getD i 0) ^ 3 := by
  induction l generalizing i with
  | nil => simp [pfrob]
  | cons x l ih =>
    rcases i with _ | i
    · simp [pfrob]
    · simpa [pfrob] using ih i

theorem toPoly_map {σ : K →+* K} (hσq : ∀ x, σ x = x ^ 3) (l : PL) :
    (toPoly θ hθ l).map σ = toPoly θ hθ (pfrob l) := by
  ext i
  rw [coeff_map, coeff_toPoly, coeff_toPoly, getD_pfrob, hσq, map_pow]

theorem getD_len {l : PL} {n : ℕ} (h : l.length ≤ n) : l.getD n 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none h]; rfl

theorem natDegree_toPoly {l : PL} (hne : l ≠ []) (hlast : l.getLast? ≠ some 0) :
    (toPoly θ hθ l).natDegree = l.length - 1 := by
  have hlen : 0 < l.length := List.length_pos_iff.2 hne
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPoly, getD_len (by omega), map_zero]
  · rw [coeff_toPoly]
    intro h0
    apply hlast
    have h1 := (F9.ev_injective θ hθ) (h0.trans (map_zero _).symm)
    rw [List.getLast?_eq_getElem?]
    simp only [List.getD_eq_getElem?_getD] at h1
    rcases hx : l[l.length - 1]? with _ | x
    · rw [hx] at h1; simp at h1
      exact absurd hne (by
        have : l[l.length - 1]? = none := hx
        rw [List.getElem?_eq_none_iff] at this
        omega)
    · rw [hx] at h1; simp at h1; rw [h1]

theorem reverse_toPoly {l : PL} (hne : l ≠ []) (hlast : l.getLast? ≠ some 0) :
    (toPoly θ hθ l).reverse = toPoly θ hθ l.reverse := by
  have hlen : 0 < l.length := List.length_pos_iff.2 hne
  have hdeg := natDegree_toPoly θ hθ hne hlast
  ext n
  rw [coeff_reverse, hdeg, coeff_toPoly, coeff_toPoly]
  by_cases hn : n < l.length
  · rw [revAt_le (by omega)]
    have : l.reverse.getD n 0 = l.getD (l.length - 1 - n) 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse hn]
    rw [this]
  · rw [revAt_eq_self_of_lt (by omega), getD_len (by omega), getD_len (by simp; omega)]

theorem frev_toPoly {l : PL} {k : F9} (h : FrevOK l k) :
    frev (toPoly θ hθ l) = toPoly θ hθ (prev l k) := by
  obtain ⟨hne, hlast, hk⟩ := h
  unfold frev prev
  rw [toPoly_pscal, reverse_toPoly θ hθ hne hlast, coeff_toPoly]
  congr 2
  have h1 : F9.ev θ hθ (l.headD 0) * F9.ev θ hθ k = 1 := by rw [← map_mul, hk, map_one]
  have h2 : l.getD 0 0 = l.headD 0 := by cases l <;> simp
  rw [h2]
  exact inv_eq_of_mul_eq_one_right h1

end CFSG.LeanEval.Ore.SUn.Small2.Q3
