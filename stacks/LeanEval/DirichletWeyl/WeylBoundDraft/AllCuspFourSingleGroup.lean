module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourDensityExchange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourSingleGroup
open Classical Complex CharacterCRT FourBoundaryAtomFamily AllCuspFourAtomDensity
open AllCuspFourDensityExchange
variable {m : ℕ} [NeZero m]
variable (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ)]
include hm hχ

theorem low_one_group_le (T t : ℝ)
    (A : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ) :
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T p t).re)≤
      (AllCuspInfiniteAFEDensity.low χ T t).re := by
  rw [low h hm χ hχ]
  simp only [Complex.re_sum,Fintype.sum_prod_type]
  let f := fun C : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ=>
    ∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.lowTerm χ C.1
      (row h χ C.1 (r,C.2)) (mass h χ C.1 (r,C.2)) T p t).re
  have H : ∑ C∈({A} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      Finset.sum_nonneg (fun r _=>(low_channel h χ C.1 (r,C.2) T t).2 hχ))
  rw [Finset.sum_singleton,Fintype.sum_sigma] at H
  calc
    _≤∑ ψ : DirichletCharacter ℂ (4*m),∑ A : OddAtom h χ ψ,∑ r : Fin 3,
        (∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ
          (row h χ ψ (r,A)) (mass h χ ψ (r,A)) T p t).re := H
    _=_ := by apply Finset.sum_congr rfl;intro ψ _;exact Finset.sum_comm

theorem short_one_group_le (T Δ t : ℝ)
    (A : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ) :
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T Δ p t).re)≤
      (AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  rw [short h hm χ hχ]
  simp only [Complex.re_sum,Fintype.sum_prod_type]
  let f := fun C : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ=>
    ∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.shortTerm χ C.1
      (row h χ C.1 (r,C.2)) (mass h χ C.1 (r,C.2)) T Δ p t).re
  have H : ∑ C∈({A} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      Finset.sum_nonneg (fun r _=>(short_channel h χ C.1 (r,C.2) T Δ t).2 hχ))
  rw [Finset.sum_singleton,Fintype.sum_sigma] at H
  calc
    _≤∑ ψ : DirichletCharacter ℂ (4*m),∑ A : OddAtom h χ ψ,∑ r : Fin 3,
        (∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ
          (row h χ ψ (r,A)) (mass h χ ψ (r,A)) T Δ p t).re := H
    _=_ := by apply Finset.sum_congr rfl;intro ψ _;exact Finset.sum_comm

end DirichletWeylBound.AllCuspFourSingleGroup
