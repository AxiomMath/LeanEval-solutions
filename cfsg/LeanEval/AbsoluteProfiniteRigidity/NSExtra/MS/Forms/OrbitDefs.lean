module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt

/-!
# Forms families: the form kinds used for orbit counts

`BLUEPRINT-MSForms.md` §3.  Two kinds of forms on `V = ι → K` (finite `K`):
* *sesquilinear kind* (`IsAltOrHerm`): `B` alternating (`σ = id`) or hermitian (`σ` a nontrivial
  involution, `ε = 1`); the orbit group is the full isometry group `isomGL B`;
* *quadratic kind*: a quadratic form `Q` with nondegenerate polar form; the orbit group is
  `isomQ Q` and the form used by the schemes is `polarBilin Q`.
Witt's extension theorem and the classification of forms over finite fields are in
`NSExtra/ClassicalForms/FormsWitt.lean` (copied from the random generation development; see Kleidman–Liebeck ch. 2 for the
classification of forms over finite fields).  This file only sets up the definitions used by
`Orbit1.lean`, `Orbit2a.lean`, `Orbit2b.lean`, `Orbit2c.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- `B` is alternating (`σ = id`) or hermitian (`σ` a nontrivial involution). -/
def IsAltOrHerm (σ : K →+* K) (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Prop :=
  (σ = RingHom.id K ∧ ∀ u, B u u = 0) ∨
    (σ ≠ RingHom.id K ∧ (∀ x, σ (σ x) = x) ∧ ∀ u v, B v u = σ (B u v))

/-- The isometry group of a quadratic form, in `GL ι K`. -/
def isomQ (Q : QuadraticForm K (ι → K)) : Subgroup (GL ι K) where
  carrier := {g | ∀ v, Q ((g : Matrix ι ι K) *ᵥ v) = Q v}
  mul_mem' {g h} hg hh v := by
    simp only [Set.mem_setOf_eq] at hg hh
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  one_mem' v := by simp
  inv_mem' {g} hg v := by
    have := hg ((g⁻¹ : GL ι K) *ᵥ v)
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    exact this.symm

end NikolovSegal.MS.Forms
