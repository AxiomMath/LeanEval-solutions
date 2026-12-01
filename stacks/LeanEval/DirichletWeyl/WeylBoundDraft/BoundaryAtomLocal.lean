module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomData
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpan
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeBoundaryClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareBoundaryClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareInverseSquarePrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierFour

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryAtomLocal

open Complex BoundaryAtomData BoundaryRowSpace BoundaryPartialFourierDecomposition
  BoundaryFourTensorRows

/-- Every modulus-one boundary row is a scalar multiple of the constant atom. -/
theorem one (χ ψ : DirichletCharacter ℂ 1) : space χ ψ ≤ generated χ := by
  intro K _
  have he : K = K (0,0) • (fun _ : ZMod 1 × ZMod 1 => (1 : ℂ)) := by
    funext cd
    have hc : cd = (0,0) := Subsingleton.elim _ _
    simp [hc]
  rw [he]
  exact (generated χ).smul_mem _ (mem_generated (Atom.one χ))

/-- The exact prime-level boundary-law space is spanned by the two local atoms. -/
theorem prime {p : ℕ} [Fact p.Prime] (χ ψ : DirichletCharacter ℂ p) :
    space χ ψ ≤ generated χ := by
  intro K hK
  obtain ⟨hu, hd, hs⟩ := hK
  have h0 : K (0,0) = 0 := by
    simpa only [zero_mul, ψ.map_nonunit not_isUnit_zero] using hs 0 0 0
  have hv := PrimeBoundaryClassification.value (fun c d => K (c,d)) ((χ⁻¹)^2) hu hd h0
  refine BoundaryRowSpan.two (generated χ)
    (mem_generated (Atom.prime_axis (Fact.out : p.Prime) χ))
    (mem_generated (Atom.prime_transverse (Fact.out : p.Prime) χ)) (K (0,1)) (K (1,0)) ?_
  rintro ⟨c,d⟩
  rw [hv c d]
  by_cases hc : c = 0 <;> simp [axis, transverse, hc]

/-- Primitive odd prime-square boundary rows are spanned by their two exact extreme atoms. -/
theorem prime_square {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ (p^2)) (hχ : χ.IsPrimitive) (ψ : DirichletCharacter ℂ (p^2)) :
    space χ ψ ≤ generated χ := by
  intro K hK
  obtain ⟨hu, hd, hs⟩ := hK
  have hv := PrimeSquareBoundaryClassification.value (fun c d => K (c,d)) ((χ⁻¹)^2) hu hd
    (BoundaryScalarSupport.prime_square _ ψ hs)
    (PrimeSquareInverseSquarePrimitive.middle_zero hp2 χ hχ (fun c d => K (c,d)) hu hd)
  refine BoundaryRowSpan.two (generated χ)
    (mem_generated (Atom.prime_square_axis (Fact.out : p.Prime) hp2 χ hχ))
    (mem_generated (Atom.prime_square_transverse (Fact.out : p.Prime) hp2 χ hχ))
    (K (0,1)) (K (1,0)) ?_
  rintro ⟨c,d⟩
  rw [hv c d]
  by_cases hc : c = 0 <;> simp [axis, transverse, hc]

/-- Modulus-four boundary rows require all three atoms, retaining the independent middle row. -/
theorem four (χ ψ : DirichletCharacter ℂ 4) : space χ ψ ≤ generated χ := by
  intro K hK
  obtain ⟨hu, hd, hs⟩ := hK
  have hd' : ∀ (u : (ZMod 4)ˣ) c d,
      K (((u⁻¹ : (ZMod 4)ˣ)*c),((u : ZMod 4)*d)) = K (c,d) := by
    intro u c d
    have h := hd u c d
    rw [BoundaryFourierFour.inverse_square χ] at h
    simpa using h
  have hv := BoundaryFourierFour.classification (fun c d => K (c,d)) hu hd'
    (BoundaryScalarSupport.prime_square (p := 2) _ ψ hs)
  refine BoundaryRowSpan.three (generated χ)
    (mem_generated (Atom.four_zero χ)) (mem_generated (Atom.four_unit χ))
    (mem_generated (Atom.four_middle χ)) (K (0,1)) (K (1,0)) (K (2,1)) ?_
  rintro ⟨c,d⟩
  rw [hv c d]
  exact classification_sum _ _ _ c d

end DirichletWeylBound.BoundaryAtomLocal
