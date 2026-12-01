module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspEvenAtomGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspAFEAtomDensity
open Classical Complex AllCuspResidueGram AllCuspEvenAtomGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- One actual atom's cubic term: original factor four, divisor denominator, packets and cutoff. -/
def term (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ) (ν : ℝ)
    (P Q : ℝ→ℂ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  (4/(CubicAFEIndex.denominator p:ℂ))*(if 0<t then
    (Real.cosh (Real.pi*t):ℂ)/(2*Real.pi:ℂ)*((Nat.totient q:ℂ)/(ν:ℂ))*
      conj (factor χ ψ K t (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p)*P t)*
      (factor χ ψ K t (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p)*Q t) else 0)

def lowTerm (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ) (ν : ℝ)
    (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  term χ ψ K ν (AFEWeightedLowPacket.packet T χ 2 (CubicAFEIndex.secondArgument p))
    (AFEWeightedLowPacket.packet T χ 1 (CubicAFEIndex.firstArgument p)) p t

def shortTerm (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ) (ν : ℝ)
    (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  term χ ψ K ν (AFEWeightedShortPacket.packet T Δ χ 2 (CubicAFEIndex.secondArgument p))
    (AFEWeightedShortPacket.packet T Δ χ 1 (CubicAFEIndex.firstArgument p)) p t

variable (α : DirichletCharacter ℂ q→Type*) [∀ ψ,Fintype (α ψ)]
    (A : ∀ ψ,α ψ→ZMod q×ZMod q→ℂ) (nA : ∀ ψ,α ψ→ℝ)
    (hM : ∀ ψ x y,matrix χ ψ ψ x y=
      ∑ a : α ψ,((q:ℂ)^2*(Nat.totient q:ℂ)/(nA ψ a:ℂ))*A ψ a x*conj (A ψ a y))

include hM in
lemma profile_term (P Q : ℝ→ℂ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    (4/(CubicAFEIndex.denominator p:ℂ))*(∑ j : AllCuspLogPackets.SingularCusp χ,
      conj (AllCuspProfileBesselCoefficients.evenValue χ j (CubicAFEIndex.left p)
        (CubicAFEIndex.left_pos p) P t)*
      AllCuspProfileBesselCoefficients.evenValue χ j (CubicAFEIndex.right p)
        (CubicAFEIndex.right_pos p) Q t)=
      ∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,term χ ψ (A ψ a) (nA ψ a) P Q p t := by
  rw [profile_of_matrix χ α A nA hM]
  by_cases ht : 0<t
  · simp only [ht,ite_true,term,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp only [ht,ite_false,term,mul_zero,Finset.sum_const_zero]

include hM in
lemma low_term (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.lowTerm χ T p t=
      ∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,lowTerm χ ψ (A ψ a) (nA ψ a) T p t := by
  exact profile_term χ α A nA hM _ _ p t

include hM in
lemma short_term (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.shortTerm χ T Δ p t=
      ∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,shortTerm χ ψ (A ψ a) (nA ψ a) T Δ p t := by
  exact profile_term χ α A nA hM _ _ p t

include hM in
/-- Original full LOW series, with original index order and positive cutoff retained. -/
lemma low_density (T t : ℝ) : AllCuspInfiniteAFEDensity.low χ T t=
    ∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,
      lowTerm χ ψ (A ψ a) (nA ψ a) T p t := by
  simp only [AllCuspInfiniteAFEDensity.low,low_term χ α A nA hM]

include hM in
lemma short_density (T Δ t : ℝ) : AllCuspInfiniteAFEDensity.short χ T Δ t=
    ∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,
      shortTerm χ ψ (A ψ a) (nA ψ a) T Δ p t := by
  simp only [AllCuspInfiniteAFEDensity.short,short_term χ α A nA hM]

include hM in
/-- The original residual includes an uncut selected term: no pointwise sign is asserted. -/
lemma low_residual (T t : ℝ) : AllCuspInfiniteAFEResidual.lowDensity χ T t=
    (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,
      lowTerm χ ψ (A ψ a) (nA ψ a) T p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t := by
  rw [AllCuspInfiniteAFEResidual.lowDensity,low_density χ α A nA hM]

include hM in
lemma short_residual (T Δ t : ℝ) : AllCuspInfiniteAFEResidual.shortDensity χ T Δ t=
    (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,
      shortTerm χ ψ (A ψ a) (nA ψ a) T Δ p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  rw [AllCuspInfiniteAFEResidual.shortDensity,short_density χ α A nA hM]

end DirichletWeylBound.AllCuspAFEAtomDensity
