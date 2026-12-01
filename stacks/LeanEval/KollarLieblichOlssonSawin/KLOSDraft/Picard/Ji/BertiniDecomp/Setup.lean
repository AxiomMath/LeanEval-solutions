module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Tangent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs

set_option maxSynthPendingDepth 3

/-!
# The setup `Setup213` of Ji Lemma 2.13 and the bad set `badTan`

Split out of `BertiniDecomp.lean` so that the base change `exists_setup213_bc` (`SetupBC.lean`) can
be proved before `BertiniDecomp.lean` (it needs `KernelExtBCA`, which is independent of `Kernel*`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The hypotheses of Ji Lemma 2.13 / Cor 2.15: `X` normal projective of dimension `n ≥ 2`,
`L₀` very ample (embedding by sections `s`, `hs`), `d ≥ 2` (and `d ≥ 3` if `(X, L₀) = (ℙ², 𝒪(1))`,
i.e. `n = 2`, `h⁰(L₀) = 3`), and the linear system `V ⊆ Γ(L₀^d)` contains the degree-`d` monomials
`Veronese f s d` (= image of `Γ(ℙᴺ, 𝒪(d))`).  This hypothesis is stable under restriction to a
member `Z(σ)`, `σ ∈ V`, which makes Cor 2.15's induction go through. -/
structure Setup213 (f : X ⟶ Spec (.of k)) (L₀ : X.Modules) [IsInvertibleModule X L₀]
    (n d : ℕ) (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) : Prop where
  npvar : NPVar X k f
  isProper : IsProper f
  two_le : 2 ≤ n
  dim_eq : topologicalKrullDim X = (n : WithBot ℕ∞)
  veronese : ContainsVeronese f L₀ d V
  two_le_d : 2 ≤ d
  exc : 3 ≤ d ∨ ¬ (n = 2 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3)

variable {L₀ : X.Modules} [IsInvertibleModule X L₀] {n d m : ℕ}

/-- The set of `w ∈ Γ(L₀^d)` which are singular at a regular closed point of `X` and whose member
`Z(w)` is reducible. -/
def badTan (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) :
    Set V :=
  {w | ∃ x : X, IsClosed ({x} : Set X) ∧ KLOS.IsRegPt x ∧
    (w : Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))) ∈
      tanSub f (tensorPowModule X L₀ (d : ℤ)) x ∧ ¬ IsIrreducible (locus w)}

end KLOS.Ji

end
