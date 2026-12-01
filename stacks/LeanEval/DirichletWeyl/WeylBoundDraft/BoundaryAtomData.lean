module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT
public import Mathlib.LinearAlgebra.Span.Defs

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryAtomData

open Complex CharacterCRT BoundaryPartialFourierDecomposition BoundaryFourTensorRows

/-- Elementary boundary rows and their genuine coprime CRT tensor compositions. -/
inductive Atom : (q : ℕ) → DirichletCharacter ℂ q → (ZMod q × ZMod q → ℂ) → Prop where
  | one (χ : DirichletCharacter ℂ 1) : Atom 1 χ (fun _ => 1)
  | prime_axis {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p) :
      Atom p χ (fun cd => axis ((χ⁻¹)^2) cd.1 cd.2)
  | prime_transverse {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p) :
      Atom p χ (fun cd => transverse ((χ⁻¹)^2) cd.1 cd.2)
  | prime_square_axis {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (χ : DirichletCharacter ℂ (p^2)) (hχ : χ.IsPrimitive) :
      Atom (p^2) χ (fun cd => axis ((χ⁻¹)^2) cd.1 cd.2)
  | prime_square_transverse {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (χ : DirichletCharacter ℂ (p^2)) (hχ : χ.IsPrimitive) :
      Atom (p^2) χ (fun cd => transverse ((χ⁻¹)^2) cd.1 cd.2)
  | four_zero (χ : DirichletCharacter ℂ 4) : Atom 4 χ (fun cd => zeroRow cd.1 cd.2)
  | four_unit (χ : DirichletCharacter ℂ 4) : Atom 4 χ (fun cd => unitRow cd.1 cd.2)
  | four_middle (χ : DirichletCharacter ℂ 4) : Atom 4 χ (fun cd => middleRow cd.1 cd.2)
  | tensor {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
      {A : ZMod m × ZMod m → ℂ} {B : ZMod n × ZMod n → ℂ}
      (hA : Atom m (leftFactor (ZMod.chineseRemainder h) χ) A)
      (hB : Atom n (rightFactor (ZMod.chineseRemainder h) χ) B) :
      Atom (m*n) χ (fun cd =>
        A (((ZMod.chineseRemainder h) cd.1).1, ((ZMod.chineseRemainder h) cd.2).1) *
        B (((ZMod.chineseRemainder h) cd.1).2, ((ZMod.chineseRemainder h) cd.2).2))

/-- The complex linear span permits atoms with different scalar-character behavior. -/
noncomputable def generated {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Submodule ℂ (ZMod q × ZMod q → ℂ) := Submodule.span ℂ {K | Atom q χ K}

/-- Every literal atom belongs to its generated submodule. -/
theorem mem_generated {q : ℕ} {χ : DirichletCharacter ℂ q} {K : ZMod q × ZMod q → ℂ}
    (hK : Atom q χ K) : K ∈ generated χ := Submodule.subset_span hK

end DirichletWeylBound.BoundaryAtomData
