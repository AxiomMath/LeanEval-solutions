module

public import Mathlib

/-!
# Conjugation of Eichler transformations by similitudes (node `om_lf_spinstab_short`)

If `x'' L = L x^σ` with `L` a `(σ, ν)`-similitude of a quadratic map `Q`, and `x` acts as the
Eichler transformation `E(u, w)`, then `x''` acts as `E(L σu, ν⁻¹ L σw)`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix QuadraticMap

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the Eichler transformation, as a function -/
@[expose] noncomputable def eich (Q : QuadraticMap K (ι → K) K) (u w v : ι → K) : ι → K :=
  v + polar Q v u • w - polar Q v w • u - (Q w * polar Q v u) • u

theorem eichler_conj (Q : QuadraticMap K (ι → K) K) (σ : K ≃+* K) (ν : K) (hν : ν ≠ 0)
    (L : Matrix ι ι K) (hL : IsUnit L.det)
    (hsim : ∀ v, Q (L *ᵥ fun i => σ (v i)) = ν * σ (Q v))
    (u w : ι → K) (x x'' : Matrix ι ι K) (hx : ∀ v, x *ᵥ v = eich Q u w v)
    (hxx : x'' * L = L * x.map σ) (v : ι → K) :
    x'' *ᵥ v = eich Q (L *ᵥ fun i => σ (u i)) (ν⁻¹ • (L *ᵥ fun i => σ (w i))) v := by
  set sg : (ι → K) → (ι → K) := fun v i => σ (v i) with hsg
  have hsgadd : ∀ a b, sg (a + b) = sg a + sg b := fun a b => by ext i; simp [hsg]
  have hsgsub : ∀ a b, sg (a - b) = sg a - sg b := fun a b => by ext i; simp [hsg]
  have hsgsmul : ∀ (c : K) a, sg (c • a) = σ c • sg a := fun c a => by ext i; simp [hsg]
  have hP : ∀ a b, polar Q (L *ᵥ sg a) (L *ᵥ sg b) = ν * σ (polar Q a b) := by
    intro a b
    simp only [polar]
    rw [← Matrix.mulVec_add, ← hsgadd, hsim, hsim, hsim, map_sub, map_sub]
    ring
  have key : ∀ v₀, x'' *ᵥ (L *ᵥ sg v₀) =
      eich Q (L *ᵥ sg u) (ν⁻¹ • (L *ᵥ sg w)) (L *ᵥ sg v₀) := by
    intro v₀
    have hmap : x.map σ *ᵥ sg v₀ = sg (x *ᵥ v₀) := by
      ext i
      simp [hsg, Matrix.mulVec, dotProduct, map_sum]
    rw [Matrix.mulVec_mulVec, hxx, ← Matrix.mulVec_mulVec, hmap, hx]
    unfold eich
    have hQw : Q (L *ᵥ sg w) = ν * σ (Q w) := hsim w
    simp only [hsgadd, hsgsub, hsgsmul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hP, QuadraticMap.polar_smul_right, QuadraticMap.map_smul, hQw, map_mul]
    match_scalars <;> (field_simp; try ring_nf; try simp [hν])
  have hdet : IsUnit L.det := hL
  have hv : v = L *ᵥ sg (fun i => σ.symm ((L⁻¹ *ᵥ v) i)) := by
    have : sg (fun i => σ.symm ((L⁻¹ *ᵥ v) i)) = L⁻¹ *ᵥ v := by ext i; simp [hsg]
    rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hdet, Matrix.one_mulVec]
  have := key (fun i => σ.symm ((L⁻¹ *ᵥ v) i))
  rwa [← hv] at this

end NikolovSegal.Quasisimple.LargeField.O
