module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourAtomGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAFEAtomDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourAtomDensity
open Classical Complex CharacterCRT FourBoundaryAtomFamily
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Only the actual principal-four scalar sectors survive in the original matrix. -/
def row (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : ZMod (4*m)×ZMod (4*m)→ℂ :=
  if leftFactor (ZMod.chineseRemainder h) ψ=1 then value h χ ψ a else 0

/-- The proved zero branch is inserted literally; no nonprincipal family is assumed admissible. -/
theorem matrix (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ ψ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    [Fintype (OddAtom h χ ψ)] (x y : ZMod (4*m)×ZMod (4*m)) :
    AllCuspResidueGram.matrix χ ψ ψ x y=
      ∑ a : Index h χ ψ,(((4*m:ℕ):ℂ)^2*(Nat.totient (4*m):ℂ)/(mass h χ ψ a:ℂ))*
        row h χ ψ a x*conj (row h χ ψ a y) := by
  by_cases hψ : leftFactor (ZMod.chineseRemainder h) ψ=1
  · simpa only [row,ite_eq_left hψ] using AllCuspFourAtomGram.matrix h hm χ ψ hχ hψ x y
  · rw [FourNonprincipalBoundary.matrix h χ ψ hψ]
    simp only [row,ite_eq_right hψ,Pi.zero_apply,mul_zero,map_zero,Finset.sum_const_zero]

/-- The original cubic atom term is zero on the literal zero row. -/
theorem term_zero (χ ψ : DirichletCharacter ℂ (4*m)) (ν : ℝ) (P Q : ℝ→ℂ)
    (p : EisensteinAFE.CubicIndex (4*m)) (t : ℝ) :
    AllCuspAFEAtomDensity.term χ ψ 0 ν P Q p t=0 := by
  simp only [AllCuspAFEAtomDensity.term,AllCuspEvenAtomGram.factor,
    AllCuspEvenAtomGram.evenChannel,AllCuspArithmeticAtomGram.channel,map_zero,
    zero_div,zero_add,mul_zero,zero_mul,ite_self]

variable (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ)]
include hm hχ

theorem low_term (T : ℝ) (p : EisensteinAFE.CubicIndex (4*m)) (t : ℝ) :
    AllCuspInfiniteAFEDensity.lowTerm χ T p t=
      ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,
        AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t :=
  AllCuspAFEAtomDensity.low_term χ (Index h χ) (row h χ) (mass h χ)
    (fun ψ x y=>matrix h hm χ ψ hχ x y) T p t

theorem short_term (T Δ : ℝ) (p : EisensteinAFE.CubicIndex (4*m)) (t : ℝ) :
    AllCuspInfiniteAFEDensity.shortTerm χ T Δ p t=
      ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,
        AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t :=
  AllCuspAFEAtomDensity.short_term χ (Index h χ) (row h χ) (mass h χ)
    (fun ψ x y=>matrix h hm χ ψ hχ x y) T Δ p t

theorem low_density (T t : ℝ) : AllCuspInfiniteAFEDensity.low χ T t=
    ∑' p,∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,
      AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t := by
  simp only [AllCuspInfiniteAFEDensity.low,low_term h hm χ hχ]

theorem short_density (T Δ t : ℝ) : AllCuspInfiniteAFEDensity.short χ T Δ t=
    ∑' p,∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,
      AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t := by
  simp only [AllCuspInfiniteAFEDensity.short,short_term h hm χ hχ]

end DirichletWeylBound.AllCuspFourAtomDensity
