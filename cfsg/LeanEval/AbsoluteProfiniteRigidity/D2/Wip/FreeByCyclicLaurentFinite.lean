module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupRationalHomology
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Finsupp.Span

@[expose] public section

/-! Finite generation of a free-by-cyclic group gives a finite Laurent homology module. -/

namespace Submission.FreeByCyclicLaurentFinite

open Submission.FreeGroupRationalHomology

noncomputable section

variable {N : Type*} [Group N] [IsFreeGroup N]
variable (φ : Multiplicative ℤ →* MulAut N)

/-- The rational exponent cocycle evaluated on the fibre component. -/
def fibreExponent (g : N ⋊[φ] Multiplicative ℤ) : HomologyWithAction φ :=
  (exponentWithAction φ g.left).toAdd

@[simp] theorem fibreExponent_one : fibreExponent φ 1 = 0 := by
  simp [fibreExponent]

theorem fibreExponent_mul (a b : N ⋊[φ] Multiplicative ℤ) :
    fibreExponent φ (a * b) = fibreExponent φ a +
      (LaurentPolynomial.T a.right.toAdd : LaurentPolynomial ℚ) • fibreExponent φ b := by
  simp only [fibreExponent, SemidirectProduct.mul_left, map_mul, toAdd_mul,
    T_smul_exponent, ofAdd_toAdd]

theorem fibreExponent_inv (a : N ⋊[φ] Multiplicative ℤ) :
    fibreExponent φ a⁻¹ =
      (LaurentPolynomial.T (-a.right.toAdd) : LaurentPolynomial ℚ) • -fibreExponent φ a := by
  rw [smul_neg]
  simp only [fibreExponent, SemidirectProduct.inv_left, map_inv, toAdd_inv,
    T_smul_exponent]
  rw [ofAdd_neg, ofAdd_toAdd, map_inv]

/-- A Laurent submodule contains the exponent vectors of every element as
soon as it contains those of a generating set of the total group. -/
theorem exponent_mem_of_generators
    (s : Set (N ⋊[φ] Multiplicative ℤ)) (hs : Subgroup.closure s = ⊤)
    (P : Submodule (LaurentPolynomial ℚ) (HomologyWithAction φ))
    (hP : ∀ g ∈ s, fibreExponent φ g ∈ P) (x : N) :
    (exponentWithAction φ x).toAdd ∈ P := by
  let K : Subgroup (N ⋊[φ] Multiplicative ℤ) :=
    { carrier := {g | fibreExponent φ g ∈ P}
      one_mem' := by
        change fibreExponent φ 1 ∈ P
        rw [fibreExponent_one]
        exact P.zero_mem
      mul_mem' := fun ha hb => by
        rw [Set.mem_ofPred_eq, fibreExponent_mul]
        exact P.add_mem ha (P.smul_mem _ hb)
      inv_mem' := fun ha => by
        rw [Set.mem_ofPred_eq, fibreExponent_inv]
        exact P.smul_mem _ (P.neg_mem ha) }
  have hK : Subgroup.closure s ≤ K := (Subgroup.closure_le K).2 hP
  rw [hs] at hK
  exact hK (show (SemidirectProduct.inl x : N ⋊[φ] Multiplicative ℤ) ∈ ⊤ from trivial)

/-- No finite-generation assumption on the free kernel is used here. -/
theorem finite_laurentHomology_of_fg
    [Group.FG (N ⋊[φ] Multiplicative ℤ)] :
    Module.Finite (LaurentPolynomial ℚ) (HomologyWithAction φ) := by
  obtain ⟨s, hs, hfinite⟩ := Group.fg_iff.mp
    (inferInstance : Group.FG (N ⋊[φ] Multiplicative ℤ))
  let P : Submodule (LaurentPolynomial ℚ) (HomologyWithAction φ) :=
    Submodule.span (LaurentPolynomial ℚ) (fibreExponent φ '' s)
  have hmem (x : N) : (exponentWithAction φ x).toAdd ∈ P :=
    exponent_mem_of_generators φ s hs P (fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩) x
  have htop : P = ⊤ := by
    apply top_unique
    intro v _
    induction v using Finsupp.induction with
    | zero => exact P.zero_mem
    | @single_add i a v hi ha hv =>
      apply P.add_mem _ (hv trivial)
      have hi' : (Finsupp.single i 1 : HomologyWithAction φ) ∈ P := by
        simpa only [exponentWithAction_of] using! hmem (IsFreeGroup.of i)
      have hsingle : a • (Finsupp.single i 1 : HomologyWithAction φ) =
          (Finsupp.single i a : HomologyWithAction φ) := by
        simp
      rw [← hsingle]
      exact P.smul_of_tower_mem a hi'
  exact Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (hfinite.image _))

end

end Submission.FreeByCyclicLaurentFinite
