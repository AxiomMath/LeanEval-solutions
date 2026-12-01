module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.RatPtFibreAux

set_option maxSynthPendingDepth 3

/-!
# Fibres of the graph map over rational points

For the graph map `φ_σ = graphMap σ f : X ∖ B ⟶ ℙᵐ_k` and a rational point `ratPtToPoint u` of `ℙᵐ`
with homogeneous coordinates `c` (`c j ≠ 0`): `φ_σ x = [c]` iff `c_j σ_i - c_i σ_j` vanishes at `x`
for all `i ≠ j`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ}

/-- **Pointwise description of `φ_σ`-fibres over a rational point.** -/
theorem graphMap_apply_eq_ratPt_iff (σ : Fin (m + 1) → Γ(L, ⊤))
    (u : KLOS.Neron.RatPt (Pn.toSpec k m)) (c : Fin (m + 1) → k) (j : Fin (m + 1)) (hcj : c j ≠ 0)
    (hcu : IsCoordsOf c u) (x : baseFreeOpen σ) :
    graphMap σ f x = (pnIso k m).hom.base (u.1.base default) ↔
      ∀ i : Fin m, x.1 ∈ KLOS.Bertini.zeroLocus L
        (bsc f (c j) • σ (j.succAbove i) - bsc f (c (j.succAbove i)) • σ j) := by
  let u' : KLOS.Neron.RatPt ((𝟙 (Pn k m)) ≫ Pn.toSpec k m) := ⟨u.1, by simpa using u.2⟩
  have hu' : ratPtOfOpen (𝟙 (Pn k m)) u' = u := Subtype.ext (by simp [ratPtOfOpen, u'])
  have hc' : IsCoordsOf c (ratPtOfOpen (𝟙 (Pn k m)) u') := by rw [hu']; exact hcu
  have hcr := coord_ratio (𝟙 (Pn k m)) u' c hc' j hcj
  have hs0 : (u'.1 ≫ (𝟙 (Pn k m)) ≫ (pnIso k m).hom) ≫
      projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _ := by
    simp only [Category.assoc, Category.id_comp, pnIso_hom_fst]
    exact u.2
  exact graphMap_apply_eq_iff_aux (f := f) σ (u'.1 ≫ (𝟙 (Pn k m)) ≫ (pnIso k m).hom) hs0 j c hcj
    hcr x

end

end KLOS.Ji

end
