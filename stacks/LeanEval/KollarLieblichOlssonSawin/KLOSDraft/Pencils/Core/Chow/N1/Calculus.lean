module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Embedding
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.BaseChange

set_option maxSynthPendingDepth 3

/-!
# N1.2 (uniform cut-out) and the sections of `L^e`

`exists_calculus` packages: (i) the choice of `e` (a common multiple of `m_0` and `⌈m_0^d N⌉`,
`L^{m_0}` very ample) and of the basis of `H⁰(X, L^e)`, with the vanishing loci of sections on all
the base changes `X_A` satisfying the axioms of `SectionCalculus`; (ii) the classical fact
(N1.1 + N1.2) that a `d`-dimensional irreducible closed subset of `ℙ^R_Ω` of degree `δ` is cut out by
the hypersurfaces of degree `δ` containing it, applied to the geometric components of `D_y ⊗ Ω`
(`deg_H Γ ≤ deg_H D_y = m_0^d deg_L D_y ≤ m_0^d N`, degree being invariant under field extension
and additive on components); (iii) the base change of the ideals of components (flat base change
of `H⁰(Γ, L^e)`, `Γ` geometrically reduced).  See `blueprint/B-chow.md` §N1.1–N1.3.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N1.1 + N1.2 (EXTERNAL / hard).** Under the degree bound `deg_L D_y ≤ N` on `S` there is a
section calculus (for some `L^e`) in which all geometric components of the `D_y ⊗ Ω`, `y ∈ S`,
are uniformly cut out by sections, and whose ideals base change. -/
theorem exists_calculus (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (S : Set (CodimOne X)) (N : ℤ) (hdeg : ∀ y ∈ S, KLOS.degree k f d L y ≤ N) :
    ∃ sc : SectionCalculus f, sc.Cutout S ∧ sc.IdealBaseChange S := by
  obtain ⟨m, ι, hι, hf, t, hFC⟩ := Calc.exists_embedding_cutout hX d hdX L hL S N hdeg
  haveI := hX.charZero
  have hred : ∀ (K : Type u) [Field K] [Algebra k K], IsReduced (XA f K) :=
    fun K _ _ => Calc.isReduced_XA hX K
  exact ⟨Calc.calculus ι hι hf hred t, Calc.calculus_cutout ι hι hf hred t S hFC,
    Calc.calculus_idealBaseChange ι hι hf hred t S⟩

end KLOS.Chow.N1

end
