module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTransverseRowDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedAtomDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourSelectedAtomPairs
open Complex CharacterCRT CompositeBoundaryAtomRows CompositeBoundaryAtomMass
open OddCompositeBoundaryAtoms BoundaryFixedScalarExpansion FourDistinguishedAtomIndices
open FourBoundaryAtomFamily AllCuspFourAtomDensity
variable {m : ℕ} [NeZero m]

/-- The typed original group is exactly its genuine tensor-row density. -/
lemma low_group (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : FixedAtom (oddCharacter h χ) ψ K) (T t : ℝ) :
    let A := ofFixed h χ ψ K hK
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T p t)=
      FourSelectedRowDensity.low h χ ψ K T t := by
  exact FourSelectedAtomDensity.group h χ ψ (ofFixed h χ ψ K hK).2 K
    (BoundaryFiniteNorm.squared K) rfl rfl (AFEWeightedLowPacket.packet T χ) t

/-- The actual transverse group exists for all original primitive4m characters,
including quadratic characters and m=1. -/
lemma selected_low_singleton (hm : m.IsCubeFree') (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T t : ℝ) (ht : 0<t) :
    ∃ A : FourDistinguishedAtomIndices.Index h χ,
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1
        (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t := by
  have hf := transverse_fixed hm (FourBoundaryAtomFamily.odd h) (oddCharacter h χ)
    (factors_isPrimitive h χ hχ).2
  refine ⟨ofFixed h χ ((oddCharacter h χ)^2) (transverseRow (oddCharacter h χ)) hf,?_⟩
  rw [low_group,FourTransverseRowDensity.low h χ hχ,ite_eq_left ht]

/-- Two DISTINCT actual original scalar/odd-atom groups have exactly twice the
selected and reflected densities after summing all three genuine four-rows. -/
lemma selected_low_pair (hm : m.IsCubeFree') (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (hsq : χ^2≠1)
    (T t : ℝ) (ht : 0<t) :
    ∃ A B : FourDistinguishedAtomIndices.Index h χ,A≠B ∧
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1
        (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t ∧
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ B.1
        (row h χ B.1 (r,B.2)) (mass h χ B.1 (r,B.2)) T p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) := by
  obtain ⟨K,hK,hpoint,hL,hS⟩ := exists_reflected hm h χ hχ hsq
  have hf := transverse_fixed hm (FourBoundaryAtomFamily.odd h) (oddCharacter h χ)
    (factors_isPrimitive h χ hχ).2
  let A := ofFixed h χ ((oddCharacter h χ)^2) (transverseRow (oddCharacter h χ)) hf
  let B := ofFixed h χ (((oddCharacter h χ)⁻¹)^2) K hK
  refine ⟨A,B,?_,?_,?_⟩
  · intro he
    have H := congrArg (fun i : FourDistinguishedAtomIndices.Index h χ=>i.2.val (1,0)) he
    change transverseRow (oddCharacter h χ) (1,0)=K (1,0) at H
    rw [transverse_point,hpoint] at H
    exact one_ne_zero H
  · dsimp only [A]
    rw [low_group,FourTransverseRowDensity.low h χ hχ,ite_eq_left ht]
  · dsimp only [B]
    rw [low_group,hL,ite_eq_left ht]

/-- The typed original group is exactly its genuine tensor-row density. -/
lemma short_group (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : FixedAtom (oddCharacter h χ) ψ K) (T Δ t : ℝ) :
    let A := ofFixed h χ ψ K hK
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T Δ p t)=
      FourSelectedRowDensity.short h χ ψ K T Δ t := by
  exact FourSelectedAtomDensity.group h χ ψ (ofFixed h χ ψ K hK).2 K
    (BoundaryFiniteNorm.squared K) rfl rfl (AFEWeightedShortPacket.packet T Δ χ) t

/-- The actual transverse group exists for all original primitive4m characters,
including quadratic characters and m=1. -/
lemma selected_short_singleton (hm : m.IsCubeFree') (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T Δ t : ℝ) (ht : 0<t) :
    ∃ A : FourDistinguishedAtomIndices.Index h χ,
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1
        (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T Δ p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  have hf := transverse_fixed hm (FourBoundaryAtomFamily.odd h) (oddCharacter h χ)
    (factors_isPrimitive h χ hχ).2
  refine ⟨ofFixed h χ ((oddCharacter h χ)^2) (transverseRow (oddCharacter h χ)) hf,?_⟩
  rw [short_group,FourTransverseRowDensity.short h χ hχ,ite_eq_left ht]

/-- Two DISTINCT actual original scalar/odd-atom groups have exactly twice the
selected and reflected densities after summing all three genuine four-rows. -/
lemma selected_short_pair (hm : m.IsCubeFree') (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (hsq : χ^2≠1)
    (T Δ t : ℝ) (ht : 0<t) :
    ∃ A B : FourDistinguishedAtomIndices.Index h χ,A≠B ∧
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1
        (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T Δ p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t ∧
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ B.1
        (row h χ B.1 (r,B.2)) (mass h χ B.1 (r,B.2)) T Δ p t)=
        2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) := by
  obtain ⟨K,hK,hpoint,hL,hS⟩ := exists_reflected hm h χ hχ hsq
  have hf := transverse_fixed hm (FourBoundaryAtomFamily.odd h) (oddCharacter h χ)
    (factors_isPrimitive h χ hχ).2
  let A := ofFixed h χ ((oddCharacter h χ)^2) (transverseRow (oddCharacter h χ)) hf
  let B := ofFixed h χ (((oddCharacter h χ)⁻¹)^2) K hK
  refine ⟨A,B,?_,?_,?_⟩
  · intro he
    have H := congrArg (fun i : FourDistinguishedAtomIndices.Index h χ=>i.2.val (1,0)) he
    change transverseRow (oddCharacter h χ) (1,0)=K (1,0) at H
    rw [transverse_point,hpoint] at H
    exact one_ne_zero H
  · dsimp only [A]
    rw [short_group,FourTransverseRowDensity.short h χ hχ,ite_eq_left ht]
  · dsimp only [B]
    rw [short_group,hS,ite_eq_left ht]

end DirichletWeylBound.FourSelectedAtomPairs
