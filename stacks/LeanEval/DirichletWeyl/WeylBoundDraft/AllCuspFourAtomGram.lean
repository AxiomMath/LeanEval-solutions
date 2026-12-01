module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourNonprincipalBoundary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourAtomGram
open Classical Complex CharacterCRT FourBoundaryAtomFamily
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Exact finite diagonalization of the ORIGINAL same-scalar cusp Gram at level 4m.
The original width factors give (4m)²phi(4m), divided by the genuine tensor mass. -/
theorem matrix (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hψ : leftFactor (ZMod.chineseRemainder h) ψ=1)
    [Fintype (OddAtom h χ ψ)] (x y : ZMod (4*m)×ZMod (4*m)) :
    AllCuspResidueGram.matrix χ ψ ψ x y=
      ∑ a : Index h χ ψ,(((4*m:ℕ):ℂ)^2*(Nat.totient (4*m):ℂ)/(mass h χ ψ a:ℂ))*
        value h χ ψ a x*conj (value h χ ψ a y) := by
  obtain ⟨p,hp⟩ := FourBoundaryExpansion.expansion h hm χ ψ hχ
  have hprim (a : Index h χ ψ) (cd : ZMod (4*m)×ZMod (4*m))
      (hn : ¬Nonempty (FiniteTopRows.Row cd.1 cd.2)) : value h χ ψ a cd=0 := by
    by_contra hz
    exact hn (primitive h χ ψ a cd.1 cd.2 hz)
  have hg (a b : Index h χ ψ) :
      FiniteRowScalarGram.value (fun c d=>value h χ ψ a (c,d))
        (fun c d=>value h χ ψ b (c,d))=
      @ite ℂ (a=b) (Classical.propDecidable (a=b)) (mass h χ ψ a:ℂ) 0 := by
    by_cases he : a=b <;> simpa only [he,ite_true,ite_false] using gram h χ ψ a b
  exact AllCuspAtomFrame.matrix_eq χ ψ (value h χ ψ) (mass h χ ψ)
    (fun a=>(positive h χ ψ a).ne') hg (mem h χ ψ hψ) hprim p hp x y

/-- All scalar characters, with a constructed finite atom index and the proved actual
zero branch when the four-factor is nonprincipal. The theorem includes m=1. -/
theorem matrix_cases (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (x y : ZMod (4*m)×ZMod (4*m)) :
    letI := oddFintype h χ ψ
    AllCuspResidueGram.matrix χ ψ ψ x y=
      if leftFactor (ZMod.chineseRemainder h) ψ=1 then
        ∑ a : Index h χ ψ,(((4*m:ℕ):ℂ)^2*(Nat.totient (4*m):ℂ)/(mass h χ ψ a:ℂ))*
          value h χ ψ a x*conj (value h χ ψ a y)
      else 0 := by
  let := oddFintype h χ ψ
  by_cases hψ : leftFactor (ZMod.chineseRemainder h) ψ=1
  · rw [ite_eq_left hψ]
    exact matrix h hm χ ψ hχ hψ x y
  · rw [ite_eq_right hψ]
    exact FourNonprincipalBoundary.matrix h χ ψ hψ x y

end DirichletWeylBound.AllCuspFourAtomGram
