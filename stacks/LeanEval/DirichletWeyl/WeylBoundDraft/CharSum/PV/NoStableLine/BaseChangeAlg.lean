module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Conjugates
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Algebraic cores for the index-two base change

* `swapInv_conj`: conjugation inverts or fixes a swap-inverted character;
* `finsum_fiberwise`: regrouping a finitely supported `finsum` along a map;
* `even_core`, `odd_core`: the contribution of the points above a closed point of even / odd degree.
-/

@[expose] public noncomputable section

namespace DirichletWeylBound.CharSum.NoStableLine

section Conj

variable {G : Type*} [Group G] {E : Type} [Field E] {H : Subgroup G} {θ : H →* Eˣ}

theorem swapInv_conj (hsymm : SwapInv H θ) (a b : G) (hb : b ∈ H) (hab : a * b * a⁻¹ ∈ H) :
    θ ⟨a * b * a⁻¹, hab⟩ = θ ⟨b, hb⟩ ∨ θ ⟨a * b * a⁻¹, hab⟩ = (θ ⟨b, hb⟩)⁻¹ := by
  by_cases ha : a ∈ H
  · left
    have : (⟨a * b * a⁻¹, hab⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_comm (θ ⟨a, ha⟩), mul_assoc, mul_inv_cancel, mul_one]
  · right
    exact hsymm a b ha hb hab

theorem IsUnitAtConj.inv {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] E] {ι' : E →+* ℂ} {a : E}
    (h : IsUnitAtConj ℓ ι' a) : IsUnitAtConj ℓ ι' a⁻¹ := fun ι'' hι => by
  rw [map_inv₀, norm_inv, h ι'' hι, inv_one]

variable (ι' : E →+* ℂ)

/-- Contribution of the two points above a closed point of even degree. -/
theorem even_core (hsymm : SwapInv H θ) (F h₁ h₂ : G) (c m : ℕ) (hF : F ^ m ∈ H)
    (h₁H : h₁ ∈ H) (h₂H : h₂ ∉ H) (hc₁ : h₁ * F ^ m * h₁⁻¹ ∈ H) (hc₂ : h₂ * F ^ m * h₂⁻¹ ∈ H)
    (hu : ‖ι' ((θ ⟨F ^ m, hF⟩ : Eˣ) : E)‖ = 1) :
    (c : ℂ) * extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) ((h₁ * F * h₁⁻¹) ^ m) +
      (c : ℂ) * extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) ((h₂ * F * h₂⁻¹) ^ m) =
    ((2 * c : ℕ) : ℝ) * (extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (F ^ m)).re := by
  have e1 : (h₁ * F * h₁⁻¹) ^ m = h₁ * F ^ m * h₁⁻¹ := conj_pow
  have e2 : (h₂ * F * h₂⁻¹) ^ m = h₂ * F ^ m * h₂⁻¹ := conj_pow
  set u : ℂ := ι' ((θ ⟨F ^ m, hF⟩ : Eˣ) : E) with hu_def
  have h1 : extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (h₁ * F ^ m * h₁⁻¹) = u := by
    rw [extendByZero, dite_eq_left hc₁]
    have := swapInv_conj hsymm h₁ (F ^ m) hF hc₁
    have hh : θ ⟨h₁ * F ^ m * h₁⁻¹, hc₁⟩ = θ ⟨F ^ m, hF⟩ := by
      have : (⟨h₁ * F ^ m * h₁⁻¹, hc₁⟩ : H) = ⟨h₁, h₁H⟩ * ⟨F ^ m, hF⟩ * ⟨h₁, h₁H⟩⁻¹ := rfl
      rw [this, map_mul, map_mul, map_inv, mul_comm (θ ⟨h₁, h₁H⟩), mul_assoc, mul_inv_cancel,
        mul_one]
    rw [hh]
  have h2 : extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (h₂ * F ^ m * h₂⁻¹) = u⁻¹ := by
    rw [extendByZero, dite_eq_left hc₂, hsymm h₂ (F ^ m) h₂H hF hc₂, Units.val_inv_eq_inv_val,
        map_inv₀]
  have h3 : extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (F ^ m) = u := by
    rw [extendByZero, dite_eq_left hF]
  rw [e1, e2, h1, h2, h3]
  have hu' : ‖u‖ = 1 := hu
  have hinv : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu']; simp
  rw [hinv, ← mul_add, Complex.add_conj]
  push_cast
  ring

/-- Contribution of the point above a closed point of odd degree. -/
theorem odd_core (hsymm : SwapInv H θ) (F h : G) (k : ℕ) (hF : F ∉ H) (ha : F ^ k ∈ H)
    (hc : h * F ^ k * h⁻¹ ∈ H) (c : ℕ) :
    (c : ℂ) * extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (h * F ^ k * h⁻¹) =
      ((c * (extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (F ^ k)).re : ℝ) : ℂ) := by
  have hcomm : F * F ^ k * F⁻¹ = F ^ k := by
    rw [mul_inv_eq_iff_eq_mul]; exact (pow_succ' F k).symm.trans (pow_succ F k)
  have hself : θ ⟨F ^ k, ha⟩ = (θ ⟨F ^ k, ha⟩)⁻¹ := by
    have := hsymm F (F ^ k) hF ha (by rw [hcomm]; exact ha)
    simpa [hcomm] using this
  have hθ : θ ⟨h * F ^ k * h⁻¹, hc⟩ = θ ⟨F ^ k, ha⟩ := by
    rcases swapInv_conj hsymm h (F ^ k) ha hc with h1 | h1
    · exact h1
    · rw [h1, ← hself]
  set u : ℂ := ι' ((θ ⟨F ^ k, ha⟩ : Eˣ) : E) with hu
  have h1 : extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (h * F ^ k * h⁻¹) = u := by
    rw [extendByZero, dite_eq_left hc, hθ]
  have h3 : extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (F ^ k) = u := by
    rw [extendByZero, dite_eq_left ha]
  have hu2 : u * u = 1 := by
    have h0 : u ≠ 0 := by
      rw [hu]; exact (map_ne_zero ι').2 (Units.ne_zero _)
    have : u = u⁻¹ := by
      rw [hu, ← map_inv₀, ← Units.val_inv_eq_inv_val, ← hself]
    calc u * u = u * u⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel₀ h0
  have hreal : ((u.re : ℝ) : ℂ) = u := by
    rcases mul_self_eq_one_iff.1 hu2 with h | h <;> simp [h]
  rw [h1, h3]
  push_cast
  rw [hreal]

end Conj

section Fiberwise

variable {A B M : Type*} [AddCommMonoid M]

/-- Regrouping a finitely supported `finsum` along a map. -/
theorem finsum_fiberwise (π : A → B) (F : A → M) (hF : (Function.support F).Finite) :
    ∑ᶠ a, F a = ∑ᶠ b, ∑ᶠ (a : A) (_ : π a = b), F a := by
  classical
  have h2 : ∀ b, ∑ᶠ (a : A) (_ : π a = b), F a = ∑ a ∈ hF.toFinset.filter (fun a => π a =
      b), F a := by
    intro b
    simp only [finsum_eq_if]
    rw [Finset.sum_filter]
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ha
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    obtain ⟨-, h⟩ := ha
    exact h h0
  simp_rw [h2]
  rw [finsum_eq_sum_of_support_subset _ (s := hF.toFinset) (by simp),
      finsum_eq_sum_of_support_subset
    (s := hF.toFinset.image π)]
  · exact (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem π ha) F).symm
  · intro b hb
    simp only [Function.mem_support, ne_eq] at hb
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    by_contra hcon
    apply hb
    apply Finset.sum_eq_zero
    intro a ha
    exfalso
    exact hcon ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩

end Fiberwise

end DirichletWeylBound.CharSum.NoStableLine
