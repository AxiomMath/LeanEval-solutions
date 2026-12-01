module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface

/-! # The group identity behind the extraction of a twisted commutator (NS07 Prop 8.2)

`A Z B Y C (φ Z)⁻¹ D (θ Y)⁻¹ E = T_{φ,θ}(ξ,η) · V₁` where `V₁` is the product
`A D C B E` with the segments twisted by fixed automorphisms, and `(Z,Y) ↦ (ξ,η)` is a bijection
for fixed `A,…,E`. -/

@[expose] public section

namespace NikolovSegal.RelComm

open KeyThm

variable {S : Type*} [Group S]

/-- The auxiliary element `U₁`. -/
def tU1 (φ θ : MulAut S) (A D : S) : S := θ⁻¹ (φ A * D)

/-- The auxiliary element `U₂`. -/
def tU2 (φ θ : MulAut S) (A C D : S) : S := φ⁻¹ (tU1 φ θ A D * C)

/-- The new first argument. -/
def tXi (φ θ : MulAut S) (A C D Z : S) : S := tU2 φ θ A C D * Z⁻¹ * A⁻¹

/-- The new second argument. -/
def tEta (φ θ : MulAut S) (A B C D Y : S) : S :=
  tU1 φ θ A D * Y⁻¹ * B⁻¹ * (tU2 φ θ A C D)⁻¹

theorem twist_identity (A B C D E Z Y : S) (φ θ : MulAut S) :
    A * Z * B * Y * C * (φ Z)⁻¹ * D * (θ Y)⁻¹ * E =
      twistComm φ θ (tXi φ θ A C D Z) (tEta φ θ A B C D Y) *
        (((θ * φ⁻¹ * θ⁻¹ * φ : MulAut S) A) * ((θ * φ⁻¹ * θ⁻¹ : MulAut S) D) *
          ((θ * φ⁻¹ : MulAut S) C) * θ B * E) := by
  have h1 : ((θ * φ⁻¹ * θ⁻¹ * φ : MulAut S) A) * ((θ * φ⁻¹ * θ⁻¹ : MulAut S) D) *
          ((θ * φ⁻¹ : MulAut S) C) * θ B * E = θ (tU2 φ θ A C D) * θ B * E := by
    simp [tU2, tU1, map_mul]
  rw [h1]
  have h2 : φ (tU2 φ θ A C D) = tU1 φ θ A D * C := by simp [tU2]
  have h3 : θ (tU1 φ θ A D) = φ A * D := by simp [tU1]
  simp only [twistComm, tXi, tEta, map_mul, map_inv, h2, h3, MulEquiv.map_inv]
  group

/-- `z ↦ a z⁻¹ b` is a bijection. -/
def invMulEquiv (a b : S) : S ≃ S :=
  ((Equiv.inv S).trans (Equiv.mulLeft a)).trans (Equiv.mulRight b)

@[simp] theorem invMulEquiv_apply (a b z : S) : invMulEquiv a b z = a * z⁻¹ * b := rfl

end NikolovSegal.RelComm
