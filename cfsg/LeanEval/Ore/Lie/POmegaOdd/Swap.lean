module

public import LeanEval.Ore.Lie.POmegaOdd.Torus

/-!
# Torus elements with square weights lie in `Ω`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Exchange `eᵢ ↔ fᵢ`, fix `z`. -/
@[expose] def swapOdd : Ix n → Ix n
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr ()) => .inr (.inr ())

theorem swapOdd_swapOdd (a : Ix n) : swapOdd (swapOdd a) = a := by
  rcases a with i | i | ⟨⟩ <;> rfl

@[expose] def pOdd (n : ℕ) (K : Type) [Field K] : GL (Ix n) K :=
  ⟨Matrix.of fun a b => if swapOdd a = b then 1 else 0,
   Matrix.of fun a b => if swapOdd a = b then 1 else 0, by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Matrix.one_apply, swapOdd_swapOdd], by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Matrix.one_apply, swapOdd_swapOdd]⟩

theorem pOdd_val : ((pOdd n K : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) =
    Matrix.of fun a b => if swapOdd a = b then 1 else 0 := rfl

theorem pOdd_mem_iso : pOdd n K ∈ IsoGrp (StatedQuadOdd n K) := by
  rw [mem_isoGrp]
  intro v
  have : Matrix.mulVec ((pOdd n K : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) v = fun a => v (swapOdd a) := by
    ext a
    simp [pOdd_val, Matrix.mulVec, dotProduct]
  rw [this]
  simp only [StatedQuadOdd, swapOdd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem hOdd_mul (s t : Fin n → Kˣ) : hOdd s * hOdd t = hOdd (s * t) := by
  ext a b
  simp only [Units.val_mul, hOdd_val, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    rcases a with i | i | ⟨⟩ <;> simp [wOdd, Matrix.diagonal_apply] <;> ring
  · simp [Matrix.diagonal_apply, hab]

theorem pOdd_conj (t : Fin n → Kˣ) :
    pOdd n K * hOdd t * (pOdd n K)⁻¹ = hOdd t⁻¹ := by
  ext a b
  have hinv : (((pOdd n K)⁻¹ : GL (Ix n) K) : Matrix (Ix n) (Ix n) K) =
      Matrix.of fun a b => if swapOdd a = b then 1 else 0 := rfl
  rw [Units.val_mul, Units.val_mul, hinv, pOdd_val, hOdd_val, hOdd_val]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rcases a with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩ <;>
    simp [swapOdd, wOdd] <;> (try (by_cases h : i = j <;> simp [h]))

theorem hOdd_one : hOdd (1 : Fin n → Kˣ) = (1 : GL (Ix n) K) := by
  ext a b
  rw [hOdd_val]
  by_cases hab : a = b
  · subst hab; rcases a with i | i | ⟨⟩ <;> simp [wOdd]
  · simp [Matrix.diagonal_apply, hab, Matrix.one_apply]

theorem hOdd_inv (s : Fin n → Kˣ) : (hOdd s)⁻¹ = (hOdd s⁻¹ : GL (Ix n) K) := by
  rw [inv_eq_iff_mul_eq_one, hOdd_mul, mul_inv_cancel, hOdd_one]

theorem hOdd_sq_mem_omega (s : Fin n → Kˣ) :
    hOdd (s * s) ∈ ⁅IsoGrp (StatedQuadOdd n K), IsoGrp (StatedQuadOdd n K)⁆ := by
  have h1 : pOdd n K * hOdd s * (pOdd n K)⁻¹ * (hOdd s)⁻¹ = (hOdd (s * s))⁻¹ := by
    rw [pOdd_conj, hOdd_inv, hOdd_inv, hOdd_mul]
    congr 1
  have h2 := Subgroup.commutator_mem_commutator (pOdd_mem_iso (n := n) (K := K)) (hOdd_mem_iso s)
  rw [commutatorElement_def, h1] at h2
  exact (Subgroup.inv_mem_iff _).1 h2

end CFSG.LeanEval.Ore
