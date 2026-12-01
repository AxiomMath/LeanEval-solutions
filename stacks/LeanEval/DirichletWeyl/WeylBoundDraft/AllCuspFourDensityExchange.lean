module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourAtomDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFourAtomChannelDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourDensityExchange
open Classical Complex CharacterCRT FourBoundaryAtomFamily AllCuspFourAtomDensity
variable {m : ℕ} [NeZero m]

/-- The proven nonprincipal zero sectors preserve actual LOW summability and positivity. -/
theorem low_channel (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (T t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t) ∧ (χ.IsPrimitive→0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t).re) := by
  by_cases hψ : leftFactor (ZMod.chineseRemainder h) ψ=1
  · simpa only [row,ite_eq_left hψ] using ActualFourAtomChannelDensity.low h χ ψ a T t
  · simp only [row,ite_eq_right hψ,AllCuspAFEAtomDensity.lowTerm,term_zero,tsum_zero,
      Complex.zero_re,le_refl,implies_true,and_true]
    exact summable_zero

/-- The proven nonprincipal zero sectors preserve actual SHORT summability and positivity. -/
theorem short_channel (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (T Δ t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t) ∧ (χ.IsPrimitive→0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t).re) := by
  by_cases hψ : leftFactor (ZMod.chineseRemainder h) ψ=1
  · simpa only [row,ite_eq_left hψ] using ActualFourAtomChannelDensity.short h χ ψ a T Δ t
  · simp only [row,ite_eq_right hψ,AllCuspAFEAtomDensity.shortTerm,term_zero,tsum_zero,
      Complex.zero_re,le_refl,implies_true,and_true]
    exact summable_zero

variable (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ)]
include hm hχ

/-- Actual per-channel absolute convergence justifies the original LOW finite/countable exchange. -/
theorem low (T t : ℝ) : AllCuspInfiniteAFEDensity.low χ T t=
    ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t := by
  rw [AllCuspFourAtomDensity.low_density h hm χ hχ]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro ψ _
    apply Summable.tsum_finsetSum
    intro a _
    exact (low_channel h χ ψ a T t).1
  · intro ψ _
    apply summable_sum
    intro a _
    exact (low_channel h χ ψ a T t).1

/-- All three four-rows of any two DISTINCT genuine odd scalar channels may be retained. -/
theorem low_two_groups_le (T t : ℝ)
    (A B : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ) (hAB : A≠B) :
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T p t).re)+
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.lowTerm χ B.1
      (row h χ B.1 (r,B.2)) (mass h χ B.1 (r,B.2)) T p t).re)≤
      (AllCuspInfiniteAFEDensity.low χ T t).re := by
  rw [low h hm χ hχ]
  simp only [Complex.re_sum,Fintype.sum_prod_type]
  let f := fun C : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ=>
    ∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.lowTerm χ C.1
      (row h χ C.1 (r,C.2)) (mass h χ C.1 (r,C.2)) T p t).re
  have H : ∑ C∈({A,B} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      Finset.sum_nonneg (fun r _=>(low_channel h χ C.1 (r,C.2) T t).2 hχ))
  rw [Finset.sum_pair hAB,Fintype.sum_sigma] at H
  calc
    _≤∑ ψ : DirichletCharacter ℂ (4*m),∑ A : OddAtom h χ ψ,∑ r : Fin 3,
        (∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ
          (row h χ ψ (r,A)) (mass h χ ψ (r,A)) T p t).re := H
    _=_ := by apply Finset.sum_congr rfl;intro ψ _;exact Finset.sum_comm

omit instAtoms in
/-- The actual finite index is constructed, rather than assumed. -/
theorem low_canonical (T t : ℝ) :
    letI : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
      fun ψ=>oddFintype h χ ψ
    AllCuspInfiniteAFEDensity.low χ T t=
      ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T p t := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  exact low h hm χ hχ T t

/-- Actual per-channel absolute convergence justifies the original SHORT finite/countable exchange. -/
theorem short (T Δ t : ℝ) : AllCuspInfiniteAFEDensity.short χ T Δ t=
    ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t := by
  rw [AllCuspFourAtomDensity.short_density h hm χ hχ]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro ψ _
    apply Summable.tsum_finsetSum
    intro a _
    exact (short_channel h χ ψ a T Δ t).1
  · intro ψ _
    apply summable_sum
    intro a _
    exact (short_channel h χ ψ a T Δ t).1

/-- All three four-rows of any two DISTINCT genuine odd scalar channels may be retained. -/
theorem short_two_groups_le (T Δ t : ℝ)
    (A B : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ) (hAB : A≠B) :
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1
      (row h χ A.1 (r,A.2)) (mass h χ A.1 (r,A.2)) T Δ p t).re)+
    (∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.shortTerm χ B.1
      (row h χ B.1 (r,B.2)) (mass h χ B.1 (r,B.2)) T Δ p t).re)≤
      (AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  rw [short h hm χ hχ]
  simp only [Complex.re_sum,Fintype.sum_prod_type]
  let f := fun C : Σ ψ : DirichletCharacter ℂ (4*m),OddAtom h χ ψ=>
    ∑ r : Fin 3,(∑' p,AllCuspAFEAtomDensity.shortTerm χ C.1
      (row h χ C.1 (r,C.2)) (mass h χ C.1 (r,C.2)) T Δ p t).re
  have H : ∑ C∈({A,B} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      Finset.sum_nonneg (fun r _=>(short_channel h χ C.1 (r,C.2) T Δ t).2 hχ))
  rw [Finset.sum_pair hAB,Fintype.sum_sigma] at H
  calc
    _≤∑ ψ : DirichletCharacter ℂ (4*m),∑ A : OddAtom h χ ψ,∑ r : Fin 3,
        (∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ
          (row h χ ψ (r,A)) (mass h χ ψ (r,A)) T Δ p t).re := H
    _=_ := by apply Finset.sum_congr rfl;intro ψ _;exact Finset.sum_comm

omit instAtoms in
/-- The actual finite index is constructed, rather than assumed. -/
theorem short_canonical (T Δ t : ℝ) :
    letI : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
      fun ψ=>oddFintype h χ ψ
    AllCuspInfiniteAFEDensity.short χ T Δ t=
      ∑ ψ : DirichletCharacter ℂ (4*m),∑ a : Index h χ ψ,∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ (row h χ ψ a) (mass h χ ψ a) T Δ p t := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  exact short h hm χ hχ T Δ t

end DirichletWeylBound.AllCuspFourDensityExchange
