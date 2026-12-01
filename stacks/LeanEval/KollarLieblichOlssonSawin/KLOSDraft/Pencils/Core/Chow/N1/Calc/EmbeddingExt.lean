module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Cutout
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2Hilb
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree

set_option maxSynthPendingDepth 3

/-!
# External inputs for `exists_embedding_cutout`

Two classical facts, stated with the projective degree of `D_y ⊂ ℙ^m_k` given through its Hilbert
polynomial (`IsProjDeg`), so as not to need `ι^*O(1)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- **(E1+E2, EXTERNAL.)** `L` ample on the projective `X` ⇒ some power `L^{m₀}`, `m₀ ≥ 1`, is very
ample, giving a closed immersion `ι : X ↪ ℙ^m_k` over `k` with `ι^*O(1) ≅ L^{m₀}`; then the
degree of `D_y ⊂ ℙ^m_k` is `(ι^*O(1))^d · D_y = m₀^d (L^d · D_y)` (Snapper numbers are homogeneous
of degree `d` in the line bundle, Stacks 0BEP / Kleiman). References: Hartshorne II.7, Stacks 01VT
(`exists_complete_system_immersion`), `KLOSDraft/LinearSystems/VeryAmple*.lean`. -/
theorem exists_very_ample_embedding [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    [IsProper f] (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    ∃ (m : ℕ) (ι : X ⟶ PS m k) (_ : IsClosedImmersion ι) (_ : f = ι ≫ projModelToSpec k m)
      (m₀ : ℕ), 1 ≤ m₀ ∧ ∀ y : CodimOne X, ∃ δ : ℕ,
        IsHilbDeg (ι.base y.1).asHomogeneousIdeal.toIdeal d δ ∧ (δ : ℤ) = (m₀ : ℤ) ^ d * KLOS.degree k f d L y := by
  obtain ⟨m, ι, hι, hf, m₀, hm₀, ⟨e⟩⟩ := Emb2.exists_embedding_O1 (f := f) L hL
  refine ⟨m, ι, hι, hf, m₀, hm₀, fun y => ?_⟩
  obtain ⟨δ, hδ, hδe⟩ := Emb2.exists_hilbDeg_O1 hX d hdX ι hι hf y
  refine ⟨δ, hδ, hδe.trans ?_⟩
  exact Emb2.degree_eq_of_iso_tensorPower d L _ m₀ e y

/-- **(A3b, EXTERNAL bridge.)** Setting: `ι : X ↪ ℙ^m_k` a closed immersion, `dim X = d+1`, `y` of
codimension one, `Ω` algebraically closed, `Γ` an irreducible component of `D_y ⊗ Ω ⊆ X_Ω`.  Then
`Γ` has a generic point whose prime `P ⊂ Ω[x]` (via the closed immersion `X_Ω ↪ ℙ^m_Ω`) satisfies:
`Γ = {w | P ≤ ptA w}`; `P` is minimal over `𝔭·Ω[x]`, `𝔭 = ι y`; and `closure {P} ⊆ ℙ^m_Ω` has
dimension `d` (all components of `D_y ⊗ Ω` have dimension `d`: `KLOSDraft/Pencils/Core/Chow/N1/Geometry`,
`Variety`).  Proof: `D_y ⊗ Ω = {w | 𝔭Ω ≤ ptA w}` by `ptA_comap_algebraMap`; the image of `jA` is
`V(I(X)Ω)` (`NeUnivAux`); specialisations are reflected by the closed embedding. -/
theorem component_bridge [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    [IsProper f] (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (y : CodimOne X) (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (Γ : Set (XA f Ω))
    (hΓ : IsComp (divA f Ω y.1) Γ) :
    ∃ P : PS m Ω, (∀ w : XA f Ω, w ∈ Γ ↔ P.asHomogeneousIdeal.toIdeal ≤ ptA ι hf Ω w) ∧
      P.asHomogeneousIdeal.toIdeal ∈
        (Ideal.map (MvPolynomial.map (algebraMap k Ω))
          (ι.base y.1).asHomogeneousIdeal.toIdeal).minimalPrimes ∧
      topologicalKrullDim (closure ({P} : Set (PS m Ω))) = d :=
  Bridge.component_bridge_core hX d hdX ι hι hf y Ω Γ hΓ

/-- **(E3.)** Every geometric component `Γ` of `D_y ⊗ Ω` is the common zero locus of the
degree-`t` forms vanishing on it, `t ≥ max 1 δ`, `δ` the degree of `D_y ⊂ ℙ^m_k`.
From `component_bridge`, `exists_hilbDeg_of_dim`, `hilbDeg_le_of_minimal`, `cutout_alg`. -/
theorem cutout_of_degree [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    [IsProper f] (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (y : CodimOne X) (δ : ℕ) (hδ : IsHilbDeg (ι.base y.1).asHomogeneousIdeal.toIdeal d δ)
    (t : ℕ) (ht : max 1 δ ≤ t)
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (Γ : Set (XA f Ω))
    (hΓ : IsComp (divA f Ω y.1) Γ) :
    Γ = ⋂ F ∈ {F : Poly m Ω | F.IsHomogeneous t ∧ ∀ w ∈ Γ, F ∈ ptA ι hf Ω w},
        {w : XA f Ω | F ∈ ptA ι hf Ω w} := by
  obtain ⟨P, hΓP, hmin, hdim⟩ := component_bridge hX d hdX ι hι hf y Ω Γ hΓ
  obtain ⟨δ', hδ'⟩ := exists_hilbDeg_of_dim P d hdim
  have hle : δ' ≤ δ := hilbDeg_le_of_minimal (ι.base y.1) P d δ δ' hδ hmin hδ'
  apply Set.Subset.antisymm
  · intro w hw
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact fun F hF => hF.2 w hw
  · intro w hw
    by_contra hwΓ
    have hPQ : ¬ P.asHomogeneousIdeal ≤ ((jA ι hf Ω).base w).asHomogeneousIdeal := fun h =>
      hwΓ ((hΓP w).2 h)
    obtain ⟨F, hFh, hFP, hFQ⟩ := cutout_alg P ((jA ι hf Ω).base w) d δ' hδ' hPQ t
      (le_trans (max_le_max le_rfl hle) ht)
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hw
    exact hFQ (hw F ⟨hFh, fun w' hw' => (hΓP w').1 hw' hFP⟩)

end KLOS.Chow.N1.Calc.Emb

end
