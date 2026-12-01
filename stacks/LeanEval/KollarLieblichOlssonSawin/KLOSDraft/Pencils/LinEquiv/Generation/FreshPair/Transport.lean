module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.SectionsEquiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeneralOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmpleAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16

set_option maxSynthPendingDepth 3

/-!
# Transport of the Bertini API (powers of a fixed ample module) to the Weil-divisor side
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- The global sections of an invertible module over a proper `k`-scheme form a finite
dimensional `k`-space. -/
theorem finiteDimensional_sections [IsProper f] (T : X.Modules) [IsInvertibleModule X T] :
    FiniteDimensional k (Stacks.Bertini.globalSections k f T) := by
  haveI : T.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f) T
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

/-- A nonzero finite dimensional space has the general member nonzero. -/
theorem isGeneral_ne_zero {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] : Bertini.IsGeneral (k := k) (fun v : V => v ≠ 0) := by
  classical
  have hpos : 0 < Module.finrank k V := Module.finrank_pos
  refine ⟨MvPolynomial.X ⟨0, hpos⟩, MvPolynomial.X_ne_zero _, fun v hv h0 => hv ?_⟩
  subst h0
  simp [Bertini.coords]

/-- Choose, for every `n ≥ 1`, a sheaf model of `𝒪(nA)` compatible with the `n`-th tensor power of a
fixed model of `𝒪(A)`, with the induced identification of global sections and of zero schemes. -/
theorem exists_transport (hX : NPVar X k f) {A : Div X} (hA : IsBasisAmple X A)
    (Mo₁ : @SheafModel X _ _ k _ (functionFieldAlgebra f) (kStr hX) A) (n : ℕ) (hn1 : 1 ≤ n) :
    letI := functionFieldAlgebra f
    ∃ (Mm : SheafModel (kStr hX) (n • A))
      (ψ : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)) ≃ₗ[k] L k (n • A)),
      ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
        Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s)) =
          zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
            (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s) := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI := Mo₁.inv'
  obtain ⟨Mm, ⟨β⟩⟩ := VeryAmpleAux.exists_sheafModel_tensorPow (kStr hX) hX.normal hc hA Mo₁ n hn1
  refine ⟨Mm, sectionsEquiv (kStr hX) Mm β, fun s => ?_⟩
  have h := e_sectionsEquiv (kStr hX) Mm β s
  have h2 := zeroSchemeOfSection_iso β (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s)
  refine Eq.trans ?_ h2
  exact congrArg (Stacks.Divisors.zeroScheme X Mm.M) h

end KLOS.FreshPair

end
