module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.ClassGroup.Surjective
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.Reduction

set_option maxSynthPendingDepth 3

/-!
# Class groups: primitive positive definite forms and the action of `SL₂(ℤ)`
-/

@[expose] public section

namespace RamanujanPetersson

theorem prim_iff {a b c : ℤ} :
    Int.gcd (Int.gcd a b) c = 1 ↔ ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1 := by
  constructor
  · intro h d ha hb hc
    have h1 : d ∣ ((Int.gcd a b : ℕ) : ℤ) := Int.dvd_coe_gcd ha hb
    have h2 : d ∣ (((Int.gcd (Int.gcd a b) c : ℕ)) : ℤ) := Int.dvd_coe_gcd h1 hc
    rw [h] at h2
    simpa using h2
  · intro h
    have h1 : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ 1 := by
      apply h
      · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
      · exact (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
      · exact Int.gcd_dvd_right _ _
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact_mod_cast this

/-- `f(p, r) > 0` for a positive definite form and `(p, r) ≠ 0`. -/
theorem form_pos {a b c p r : ℤ} (ha : 0 < a) (hd : 0 < 4 * a * c - b ^ 2) (hpr : p ≠ 0 ∨ r ≠ 0) :
    0 < a * p ^ 2 + b * p * r + c * r ^ 2 := by
  have h4 : 4 * a * (a * p ^ 2 + b * p * r + c * r ^ 2) =
      (2 * a * p + b * r) ^ 2 + (4 * a * c - b ^ 2) * r ^ 2 := by ring
  by_contra hneg
  push Not at hneg
  have hr : r = 0 := by
    by_contra hr0
    have : 0 < r ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a * p + b * r)]
  subst hr
  have hp : p ≠ 0 := by simpa using hpr
  have : 0 < p ^ 2 := by positivity
  nlinarith

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

theorem IsPF.of_comp {a b c p q r w : ℤ} (h : Q.IsPF a b c) (hdet : p * w - q * r = 1) :
    Q.IsPF (a * p ^ 2 + b * p * r + c * r ^ 2) (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w)
      (a * q ^ 2 + b * q * w + c * w ^ 2) := by
  have hdisc : 4 * (a * p ^ 2 + b * p * r + c * r ^ 2) * (a * q ^ 2 + b * q * w + c * w ^ 2) -
      (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) ^ 2 = 4 * a * c - b ^ 2 := by
    linear_combination (4 * a * c - b ^ 2) * (p * w - q * r + 1) * hdet
  have hΔ : 0 < 4 * a * c - b ^ 2 := by
    have := h.disc; have := Q.neg; omega
  refine ⟨form_pos h.pos hΔ ?_, by rw [← h.disc]; linear_combination hdisc, ?_⟩
  · by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hdet
    simp at hdet
  · rw [prim_iff]
    intro d hda hdb hdc
    have hp := prim_iff.1 h.prim
    have comb : ∀ u v w' : ℤ, d ∣ u * (a * p ^ 2 + b * p * r + c * r ^ 2) +
        v * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
        w' * (a * q ^ 2 + b * q * w + c * w ^ 2) := fun u v w' =>
      dvd_add (dvd_add (hda.mul_left u) (hdb.mul_left v)) (hdc.mul_left w')
    apply hp d
    · have ea : a = w ^ 2 * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (-w * r) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          r ^ 2 * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-a * (p * w - q * r + 1)) * hdet
      rw [ea]; exact comb _ _ _
    · have eb : b = (-2 * w * q) * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (w * p + q * r) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          (-2 * r * p) * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-b * (p * w - q * r + 1)) * hdet
      rw [eb]; exact comb _ _ _
    · have ec : c = q ^ 2 * (a * p ^ 2 + b * p * r + c * r ^ 2) +
          (-q * p) * (2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) +
          p ^ 2 * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
        linear_combination (-c * (p * w - q * r + 1)) * hdet
      rw [ec]; exact comb _ _ _

end QOrd

end RamanujanPetersson
