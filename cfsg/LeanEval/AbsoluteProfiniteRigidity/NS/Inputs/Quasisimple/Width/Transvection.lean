module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SL
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Tactic.NoncommRing

/-!
# Transvections are commutators (node `w-transv`, W3)

Steinberg: `[1 + e_{ik}, 1 + c e_{kj}] = 1 + c e_{ij}` for `i, j, k` pairwise distinct.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The transvection `1 + c e_{ij}` (`i ≠ j`) as an element of `SL_ι(K)`. -/
@[expose] def trSL (i j : ι) (hij : i ≠ j) (c : K) : SpecialLinearGroup ι K :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩

theorem trSL_coe (i j : ι) (hij : i ≠ j) (c : K) :
    ((trSL i j hij c : SpecialLinearGroup ι K) : Matrix ι ι K) = 1 + Matrix.single i j c := rfl

theorem trSL_comm (i j k : ι) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (c : K) :
    trSL i k hik 1 * trSL k j hkj c * (trSL i k hik 1)⁻¹ * (trSL k j hkj c)⁻¹ = trSL i j hij c := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (1 + Matrix.single i k (1 : K)) * (1 + Matrix.single k j c) =
    (1 + Matrix.single i j c) * (1 + Matrix.single k j c) * (1 + Matrix.single i k (1 : K))
  have hAB : Matrix.single i k (1 : K) * Matrix.single k j c = Matrix.single i j c := by
    rw [Matrix.single_mul_single_same, one_mul]
  have hB : Matrix.single k j c * Matrix.single k j c = 0 :=
    Matrix.single_mul_single_of_ne c k j k hkj.symm c
  have hBA : Matrix.single k j c * Matrix.single i k (1 : K) = 0 :=
    Matrix.single_mul_single_of_ne c k j i hij.symm 1
  rw [← hAB]
  set A := Matrix.single i k (1 : K)
  set B := Matrix.single k j c
  have e : (1 + A * B) * (1 + B) * (1 + A) = (1 + A) * (1 + B) +
      (A * (B * B) + B * A + A * (B * A) + A * (B * B) * A) := by noncomm_ring
  rw [e, hB, hBA]; simp

/-- Every transvection is a single commutator as soon as the index set has `≥ 3` elements. -/
theorem isCommProd_trSL (hι : 3 ≤ Fintype.card ι) (i j : ι) (hij : i ≠ j) (c : K) :
    IsCommProd 1 (trSL i j hij c) := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : ι, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset ι) ⊆ {i, j} := fun k _ => by
      by_cases hk : k = i
      · simp [hk]
      · simp [hcon k hk]
    have := Finset.card_le_card this
    have h2 : ({i, j} : Finset ι).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  rw [← trSL_comm i j k hki.symm hkj hij c]
  exact isCommProd_one _ _

end NikolovSegal.Quasisimple.Width
