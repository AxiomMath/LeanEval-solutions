module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddAtomGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAFEAtomDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOddAtomDensity
open Classical Complex BoundaryFixedScalarExpansion
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hχ : χ.IsPrimitive)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]

include hq ho hχ

/-- Actual odd cube-free all-cusp LOW terms, indexed by every distinct genuine compatible atom. -/
theorem low_term (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.lowTerm χ T p t=
      ∑ ψ : DirichletCharacter ℂ q,
        ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
          AllCuspAFEAtomDensity.lowTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T p t := by
  exact AllCuspAFEAtomDensity.low_term χ
    (fun ψ=>{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A})
    (fun _ A=>A.val) (fun _ A=>BoundaryFiniteNorm.squared A.val)
    (fun ψ x y=>AllCuspOddAtomGram.matrix χ ψ hq ho hχ x y) T p t

theorem short_term (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.shortTerm χ T Δ p t=
      ∑ ψ : DirichletCharacter ℂ q,
        ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
          AllCuspAFEAtomDensity.shortTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T Δ p t := by
  exact AllCuspAFEAtomDensity.short_term χ
    (fun ψ=>{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A})
    (fun _ A=>A.val) (fun _ A=>BoundaryFiniteNorm.squared A.val)
    (fun ψ x y=>AllCuspOddAtomGram.matrix χ ψ hq ho hχ x y) T Δ p t

/-- Original full LOW series with no finite/countable rearrangement. -/
theorem low_density (T t : ℝ) : AllCuspInfiniteAFEDensity.low χ T t=
    ∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
      ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
        AllCuspAFEAtomDensity.lowTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T p t := by
  simp only [AllCuspInfiniteAFEDensity.low,low_term χ hq ho hχ]

theorem short_density (T Δ t : ℝ) : AllCuspInfiniteAFEDensity.short χ T Δ t=
    ∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
      ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
        AllCuspAFEAtomDensity.shortTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T Δ p t := by
  simp only [AllCuspInfiniteAFEDensity.short,short_term χ hq ho hχ]

/-- The original residual, including its uncut selected sixth subtraction. -/
theorem low_residual (T t : ℝ) : AllCuspInfiniteAFEResidual.lowDensity χ T t=
    (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
      ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
        AllCuspAFEAtomDensity.lowTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T p t)-
      (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t := by
  rw [AllCuspInfiniteAFEResidual.lowDensity,low_density χ hq ho hχ]

theorem short_residual (T Δ t : ℝ) : AllCuspInfiniteAFEResidual.shortDensity χ T Δ t=
    (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
      ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
        AllCuspAFEAtomDensity.shortTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T Δ p t)-
      (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  rw [AllCuspInfiniteAFEResidual.shortDensity,short_density χ hq ho hχ]

omit instAtoms in
/-- Canonical finite indexing is constructed from genuine disjoint nonzero atom supports. -/
theorem low_canonical (T t : ℝ) :
    letI : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
      fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
    AllCuspInfiniteAFEResidual.lowDensity χ T t=
      (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
        ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
          AllCuspAFEAtomDensity.lowTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t := by
  let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
    fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
  exact low_residual χ hq ho hχ T t

omit instAtoms in
theorem short_canonical (T Δ t : ℝ) :
    letI : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
      fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
    AllCuspInfiniteAFEResidual.shortDensity χ T Δ t=
      (∑' p : EisensteinAFE.CubicIndex q,∑ ψ : DirichletCharacter ℂ q,
        ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
          AllCuspAFEAtomDensity.shortTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T Δ p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
    fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
  exact short_residual χ hq ho hχ T Δ t

end DirichletWeylBound.AllCuspOddAtomDensity
