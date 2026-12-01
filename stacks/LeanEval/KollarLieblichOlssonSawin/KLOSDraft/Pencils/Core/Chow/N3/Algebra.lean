module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# N3: ring-theoretic lemmas (domination of valuation rings)

Pure commutative algebra used in `Field.lean`: all rings embed into one field `K`.
-/

@[expose] public noncomputable section

namespace KLOS.Chow.N3

variable {K : Type*} [Field K]

/-- A ring `B ↪ K` dominating a valuation ring `A ⊆ K` (via a local map `A → B` over `K`) is
contained in `A`. -/
theorem range_le_of_local {A B : Type*} [CommRing A] [CommRing B] (α : A →+* K) (β : B →+* K)
    (hβ : Function.Injective β) (γ : A →+* B) [IsLocalHom γ] (hγ : β.comp γ = α)
    (hval : ∀ x : K, x ≠ 0 → x ∈ α.range ∨ x⁻¹ ∈ α.range) : β.range ≤ α.range := by
  rintro _ ⟨b, rfl⟩
  by_contra hb
  have hb0 : β b ≠ 0 := fun h => hb ⟨0, by simp [h]⟩
  rcases hval _ hb0 with h | ⟨a, ha⟩
  · exact hb h
  · have h1 : β (γ a * b) = 1 := by
      have : β (γ a) = α a := by rw [← hγ]; rfl
      rw [map_mul, this, ha]; exact inv_mul_cancel₀ hb0
    have h2 : γ a * b = 1 := hβ (by simpa using h1)
    have hu : IsUnit a := IsLocalHom.map_nonunit (f := γ) a (IsUnit.of_mul_eq_one b h2)
    obtain ⟨a', ha'⟩ := hu.exists_right_inv
    apply hb
    refine ⟨a', ?_⟩
    have h3 : α a * α a' = 1 := by rw [← map_mul, ha', map_one]
    rw [ha] at h3
    have := mul_left_cancel₀ (inv_ne_zero hb0) (h3.trans (inv_mul_cancel₀ hb0).symm)
    exact this

/-- Key step: `δ : D → F` with `D` a valuation ring of the subfield `F` and `ψ0 : D → B` local
with `B ↪ K`: then `F ∩ B = D`. -/
theorem mem_range_of_mem_range {D B : Type*} [CommRing D] [CommRing B] (F : Subfield K)
    (δ : D →+* K) (hδ : Function.Injective δ) (β : B →+* K) (hβ : Function.Injective β)
    (ψ0 : D →+* B) [IsLocalHom ψ0] (h : β.comp ψ0 = δ)
    (hval : ∀ x ∈ F, x ≠ 0 → x ∈ δ.range ∨ x⁻¹ ∈ δ.range) {x : K} (hxF : x ∈ F)
    (hxB : x ∈ β.range) : x ∈ δ.range := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx ⟨0, by simp [h0]⟩
  rcases hval x hxF hx0 with h1 | ⟨r, hr⟩
  · exact hx h1
  · obtain ⟨b, rfl⟩ := hxB
    have h1 : β (b * ψ0 r) = 1 := by
      have : β (ψ0 r) = δ r := by rw [← h]; rfl
      rw [map_mul, this, hr]; exact mul_inv_cancel₀ hx0
    have h2 : b * ψ0 r = 1 := hβ (by simpa using h1)
    have hu : IsUnit r := IsLocalHom.map_nonunit (f := ψ0) r (IsUnit.of_mul_eq_one b (by rw [mul_comm]; exact h2))
    obtain ⟨r', hr'⟩ := hu.exists_right_inv
    apply hx
    refine ⟨r', ?_⟩
    have h3 : δ r * δ r' = 1 := by rw [← map_mul, hr', map_one]
    rw [hr] at h3
    exact mul_left_cancel₀ (inv_ne_zero hx0) (h3.trans (inv_mul_cancel₀ hx0).symm)

/-- The inverse of a nonzero nonunit of `D` is not in `B`. -/
theorem inv_notMem_range {D B : Type*} [CommRing D] [CommRing B] (F : Subfield K)
    (δ : D →+* K) (hδ : Function.Injective δ) (hδF : ∀ r, δ r ∈ F) (β : B →+* K)
    (hβ : Function.Injective β) (ψ0 : D →+* B) [IsLocalHom ψ0] (h : β.comp ψ0 = δ)
    (hval : ∀ x ∈ F, x ≠ 0 → x ∈ δ.range ∨ x⁻¹ ∈ δ.range) {r : D} (hr0 : r ≠ 0)
    (hr : ¬ IsUnit r) : (δ r)⁻¹ ∉ β.range := by
  intro hmem
  have hne : δ r ≠ 0 := fun h0 => hr0 (hδ (by simpa using h0))
  obtain ⟨r', hr'⟩ := mem_range_of_mem_range F δ hδ β hβ ψ0 h hval (F.inv_mem (hδF r)) hmem
  apply hr
  refine IsUnit.of_mul_eq_one r' (hδ ?_)
  rw [map_mul, mul_comm, hr', map_one]
  exact inv_mul_cancel₀ hne

/-- Lift of a ring map `δ : D → K` through an embedding `α : A ↪ K` whose range contains the image
and which reflects units. -/
theorem exists_local_lift {D A : Type*} [CommRing D] [CommRing A] (δ : D →+* K)
    (α : A →+* K) (hα : Function.Injective α) (hle : ∀ r, δ r ∈ α.range)
    (hloc : ∀ r, (∃ a, α a * δ r = 1) → IsUnit r) :
    ∃ ψ : D →+* A, α.comp ψ = δ ∧ IsLocalHom ψ := by
  let e := RingEquiv.ofBijective α.rangeRestrict
    ⟨fun x y h => hα (congrArg Subtype.val h), α.rangeRestrict_surjective⟩
  let ψ : D →+* A := (e.symm : α.range →+* A).comp (δ.codRestrict α.range hle)
  have hψ : ∀ r, α (ψ r) = δ r := by
    intro r
    have := e.apply_symm_apply ⟨δ r, hle r⟩
    have h2 := congrArg Subtype.val this
    exact h2
  refine ⟨ψ, RingHom.ext hψ, ⟨fun r hu => hloc r ?_⟩⟩
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  refine ⟨a, ?_⟩
  have : α (ψ r * a) = 1 := by rw [ha, map_one]
  rwa [map_mul, hψ, mul_comm] at this

end KLOS.Chow.N3

end
