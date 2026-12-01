module

public import LeanEval.Ore.Lie.PSU.Three.EG

/-!
# Abstract Levi–Ellers–Gordeev lemmas

These are group-theoretic and independent of the classical group at hand.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- If `d` normalises the finite subgroup `R` and centralises no nontrivial element of `R`,
then every element of `d R` is `R`-conjugate to `d`. -/
theorem conj_surj_abstract (R : Subgroup G) [Finite R] (d : G)
    (hN : ∀ x ∈ R, d⁻¹ * x * d ∈ R) (hC : ∀ z ∈ R, z * d = d * z → z = 1) :
    ∀ y ∈ R, ∃ A ∈ R, A * d * A⁻¹ = d * y := by
  let ψ : R → R := fun x =>
    ⟨d⁻¹ * (x : G) * d * (x : G)⁻¹, R.mul_mem (hN x x.2) (R.inv_mem x.2)⟩
  have hinj : Function.Injective ψ := by
    intro x y hxy
    have h1 : d⁻¹ * (x : G) * d * (x : G)⁻¹ = d⁻¹ * (y : G) * d * (y : G)⁻¹ :=
      congrArg Subtype.val hxy
    have h2 : (x : G) * d * (x : G)⁻¹ = (y : G) * d * (y : G)⁻¹ := by
      have := congrArg (fun Z => d * Z) h1
      simpa [mul_assoc] using this
    have h3 : (y : G)⁻¹ * (x : G) * d = d * ((y : G)⁻¹ * (x : G)) := by
      have : (y : G)⁻¹ * ((x : G) * d * (x : G)⁻¹) * (x : G) =
          (y : G)⁻¹ * ((y : G) * d * (y : G)⁻¹) * (x : G) := by rw [h2]
      simpa [mul_assoc] using this
    have h4 := hC _ (R.mul_mem (R.inv_mem y.2) x.2) h3
    apply Subtype.ext
    have := congrArg ((y : G) * ·) h4
    simpa using this
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro y hy
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  refine ⟨x, x.2, ?_⟩
  have := congrArg (fun Z : R => d * (Z : G)) hx
  simp only [ψ] at this
  rw [← this]
  group

/-- **Levi–Ellers–Gordeev.** In a group with subgroups `R`, `R'` (opposite unipotent radicals)
inside `H`, and elements `h, l, k ∈ H` with `k h⁻¹ k⁻¹ = h⁻¹ l`, such that `h` and `h⁻¹ l` can be
moved by `R`, resp. `R'`-conjugation onto any element of `h R`, resp. `(h⁻¹ l) R'`, every product
`x l z` (`x ∈ R`, `z ∈ R'`) is a commutator of two elements of `H`. -/
theorem levi_eg (H R R' : Subgroup G) (hR : R ≤ H) (hR' : R' ≤ H) (h l k : G) (hh : h ∈ H)
    (hk : k ∈ H) (hN : ∀ x ∈ R, h⁻¹ * x * h ∈ R) (hkl : k * h⁻¹ * k⁻¹ = h⁻¹ * l)
    (c1 : ∀ y ∈ R, ∃ A ∈ R, A * h * A⁻¹ = h * y)
    (c2 : ∀ y ∈ R', ∃ B ∈ R', B * (h⁻¹ * l) * B⁻¹ = (h⁻¹ * l) * y) :
    ∀ x ∈ R, ∀ z ∈ R', CFSG.LeanEval.Ore.SU3.IsCommIn H (x * l * z) := by
  intro x hx z hz
  obtain ⟨A, hA, hAeq⟩ := c1 _ (hN x hx)
  obtain ⟨B, hB, hBeq⟩ := c2 z hz
  have e1 : x * h = A * h * A⁻¹ := by rw [hAeq]; group
  have e2 : (h⁻¹ * l) * z = (B * k) * h⁻¹ * (B * k)⁻¹ := by
    rw [← hBeq, ← hkl]; group
  have key : x * l * z = A * ⁅h, A⁻¹ * (B * k)⁆ * A⁻¹ := by
    calc x * l * z = (x * h) * ((h⁻¹ * l) * z) := by group
      _ = _ := by rw [e1, e2, commutatorElement_def]; group
  rw [key]
  have hAH : A ∈ H := hR hA
  have hCH : B * k ∈ H := H.mul_mem (hR' hB) hk
  have : CFSG.LeanEval.Ore.SU3.IsCommIn H ⁅h, A⁻¹ * (B * k)⁆ :=
    ⟨h, hh, A⁻¹ * (B * k), H.mul_mem (H.inv_mem hAH) hCH, by rw [commutatorElement_def]⟩
  exact this.conj hAH

end CFSG.LeanEval.Ore.SU3
