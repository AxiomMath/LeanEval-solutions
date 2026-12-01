module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV10

set_option maxSynthPendingDepth 3

/-!
# Spreading out `(X, L₀, d)` to a finitely generated subfield (EGA IV 8), decomposed

`exists_spreadOut_pow` (`DescentNTD.lean`) is assembled from two named proved nodes:

* `exists_spread_model` (A): the scheme `X₀/k₀`, the very ample `L₀'`, the isomorphism
  `e : X₀,k ≅ X` and the identification `e^* L₀^d ≅ (L₀'^d)_k`.  Proof plan: `X` is projective, so
  of finite presentation over `k`; EGA IV 8.8.2 / `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`
  gives `X_A` over a f.g. `ℤ`-subalgebra `A ⊆ k` with `X_A ⊗ k ≅ X`; `L₀` and the closed immersion
  into `ℙᴺ` spread likewise; `k₀ := Frac A`.  Normality, integrality, dimension descend along the
  field extension `k₀ ⊆ k` (faithfully flat), and `k₀` is algebraically closed in `K(X₀) ⊆ K(X)`.
* `exists_spread_sections` (B): `V₀ = ⊤` has a `k₀`-basis, flat base change `Γ(X₀, M) ⊗ k ≅ Γ(X, M_k)`
  gives the semilinear `emb` matching bases, and zero schemes commute with base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **(A) The model.** -/
theorem exists_spread_model {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))] :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀)
      (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀) (_ : 3 ≤ topologicalKrullDim X₀)
      (L₀' : X₀.Modules) (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀')
      (_ : IsVeryAmpleModule f₀ L₀')
      (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2
        (tensorPowModule X₀ L₀' (d : ℤ)))
      (e : Bertini.baseChange f₀ k ≅ X) (_ : e.hom ≫ f = Lefschetz.bcStruct f₀ k),
      Nonempty ((Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))) :=
  exists_spread_model_aux hX hdim L₀ hL₀ hd

/-- **(B) Sections and zero schemes.**  For a model as in (A), `V₀ = ⊤` and the transport of
sections along `e` and `eL` is a semilinear isomorphism `Γ(X₀, L₀'^d) → Γ(X, L₀^d)` (flat base
change) that matches `k₀`- and `k`-bases, and the zero scheme of `s₀` base-changes to that of `emb s₀`. -/
theorem exists_spread_sections {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : V = ⊤)
    {k₀ : Type u} [Field k₀] [Algebra k₀ k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)}
    [IsIntegral X₀] [IsLocallyNoetherian X₀] [IsProper f₀]
    {L₀' : X₀.Modules} [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀']
    [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 (tensorPowModule X₀ L₀' (d : ℤ))]
    (e : Bertini.baseChange f₀ k ≅ X) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
    (eL : (Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))) :
    ∃ (V₀ : Submodule k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ L₀' (d : ℤ))))
      (_ : V₀ = ⊤)
      (n : ℕ) (b₀ : Module.Basis (Fin n) k₀ V₀) (b : Module.Basis (Fin n) k V)
      (emb : V₀ →ₛₗ[algebraMap k₀ k] V), (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : V₀, ∃ eZ : Bertini.baseChange
          ((zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ f₀) k ≅
          (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subscheme,
        eZ.hom ≫ (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subschemeι =
          Lefschetz.bcMap (f := f₀) k (zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫
            e.hom :=
  exists_spread_sections_proof L₀ V hV e he eL

/-! ### General version for `V ⊇ Veronese` (proved; the `V = ⊤` pair above is kept) -/

/-- **General version (ContainsVeronese).**  The model, together with the spread-out linear system.  `(X, L₀, d, V)` with `L₀` very
ample (given by sections `s`) and `V ⊇ Veronese s d` descends to a model over a subfield `k₀ ⊆ k`
f.g. over `ℚ`: the scheme `X₀/k₀`, a very ample `L₀'`, the isomorphism `e : X₀,k ≅ X`, the
identification `eL : e^* L₀^d ≅ (L₀'^d)_k`, a subspace `V₀ ⊆ Γ(X₀, L₀'^d)` which again
`ContainsVeronese` (the closed immersion data `s` is spread out together with `X`, `L₀`, `V`), and
a semilinear `emb : V₀ → V` matching bases and compatible with zero schemes of sections.

Proof plan: `X` is projective, so of finite presentation over `k`; EGA IV 8.8.2 /
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` gives `X_A` over a f.g.
`ℤ`-subalgebra `A ⊆ k` with `X_A ⊗ k ≅ X`; `L₀`, the sections `s` and the closed immersion into `ℙᴺ`
spread likewise; a `k`-basis of `V` (finite) is spread by enlarging `A` (flat base change
`Γ(X_A, M) ⊗ k ≅ Γ(X, M_k)`), `k₀ := Frac A`, `V₀` the `k₀`-span of the spread basis.
`Veronese s₀ d ≤ V₀` because `Veronese s₀ d ⊗ k = Veronese s d ≤ V = V₀ ⊗ k` and `V₀ ⊗ k ∩ Γ(X₀) = V₀`
(faithful flatness).  Normality, integrality, dimension descend along `k₀ ⊆ k`, and `k₀` is
algebraically closed in `K(X₀) ⊆ K(X)`.  Zero schemes commute with base change. -/
theorem exists_spread_model_V {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : ContainsVeronese f L₀ d V) :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀)
      (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀) (_ : 3 ≤ topologicalKrullDim X₀)
      (L₀' : X₀.Modules) (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀')
      (_ : IsVeryAmpleModule f₀ L₀')
      (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2
        (tensorPowModule X₀ L₀' (d : ℤ)))
      (V₀ : Submodule k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ L₀' (d : ℤ))))
      (_ : ContainsVeronese f₀ L₀' d V₀)
      (e : Bertini.baseChange f₀ k ≅ X) (_ : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
      (_ : Nonempty ((Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))))
      (n : ℕ) (b₀ : Module.Basis (Fin n) k₀ V₀) (b : Module.Basis (Fin n) k V)
      (emb : V₀ →ₛₗ[algebraMap k₀ k] V), (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : V₀, ∃ eZ : Bertini.baseChange
          ((zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ f₀) k ≅
          (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subscheme,
        eZ.hom ≫ (zs f (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subschemeι =
          Lefschetz.bcMap (f := f₀) k (zs f₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫
            e.hom :=
  exists_spread_model_proof hX hdim L₀ hL₀ hd V hV

end KLOS.Ji

end
