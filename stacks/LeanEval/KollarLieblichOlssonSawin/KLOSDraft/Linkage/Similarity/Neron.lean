module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.External
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Detect8511
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.DescentWire

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Relations among base points of a pencil on a surface (book 8.4.7), and the rank-one criterion
(book 8.5.11)

Setting for 8.4.7: `S` a normal projective surface over `K`, `L` an invertible sheaf on `S` and
`s₀, s₁ ∈ H⁰(S, L)` spanning a pencil `C_u = Z(s₀ + u s₁)`, `u ∈ K`. The members `C_u` are the
closed subschemes `zeroSchemeOfSection`; `V ⊂ S` is the regular locus, so that
`Cl(S) ≅ Pic(V)` and the image of `Cl(S) → Pic(C_u)` is `ImCl V (jC u)` (inside `Cl(C_u)`).
The matrix `m i j` is the local intersection multiplicity of `B_j` with `C_u` at `p_i(u)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- **Corollary 8.4.7 (from Néron's theorem).** `S` a normal projective surface over a field `K`
of char 0 (so `K` is not locally finite), `(s₀, s₁)` a pencil of sections of an invertible sheaf
`L` with finite base locus `{p₁, …, p_r}` of closed points, `V ⊂ S` the regular locus, `G ⊂ K`
cofinite such that for `u ∈ G` the member `C_u` is an integral smooth curve inside `V`.
`B_j` (`j ∈ J`) are the components of the reducible members together with an irreducible member;
*all* members are meant: those over every closed point of `𝔸¹_K` (and `∞`), i.e. `M_g = Z(g(s₀,-s₁))`
for the irreducible binary forms `g` (`hBcomp`; `g = X - uY` gives the `K`-rational members).
(Quantifying only over `u : K` is false: see `blueprint/B-descent.md` §1.2.)
Then there is an infinite set `N ⊂ G` such that for `u ∈ N` and every labelling `p_i(u)` of the base
points as points of `C_u`: for integers `aᵢ`, some positive multiple of `Σ aᵢ [pᵢ(u)]` lies in
the image of `Cl(S)` in `Pic(C_u)` iff `(aᵢ)` is a `ℚ`-combination of the rows
`(i_{pᵢ}(B_j, C_u))_i`, `j ∈ J`. -/
theorem relations_of_base_points (hS : NPVar S K gS) [IsIntegral S] [IsLocallyNoetherian S]
    (hdim : topologicalKrullDim S = 2) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
    (r : ℕ) (p : Fin r → S) (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (V : S.Opens) (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    (G : Set K) (hGcof : Gᶜ.Finite)
    (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS) ∧
      Set.range (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ⊆ V)
    (J : Type) [Fintype J] (B : J → CodimOne S)
    (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
    (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
    (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS)) :
    ∃ N : Set K, N.Infinite ∧ ∀ u ∈ N, ∃ hu : u ∈ G,
      haveI := (hG u hu).1
      haveI := (hG u hu).2.1
      ∀ (a : Fin r → ℤ) (pu : Fin r → CodimOne (pencilMember L s₀ s₁ u gS)),
        (∀ i, (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
          (pu i).1 = p i) →
        ((∃ q : ℕ, 0 < q ∧
          (q : ℤ) • ∑ i, a i • ptClass (pu i) ∈
            ImCl V (IsOpenImmersion.lift V.ι
              (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
              (by rw [Scheme.Opens.range_ι]; exact (hG u hu).2.2.2)))
          ↔ ∃ b : J → ℚ, ∀ i, (a i : ℚ) =
            ∑ j, ((intersMult (Stacks.Chow.zeroSchemeOfSection S L
              (pencilSec L s₀ s₁ u gS)).subschemeι (pu i).1 (B j).1).toNat : ℚ) * b j) :=
  KLOS.Lsim.relations_of_base_points_of_ntd hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B
    hBsub hBcomp hBirr

/-- **Corollary 8.5.11 (rank-one criterion).** `X` normal projective over `k`, `V ⊂ X` its regular
locus, `C ⊂ V` a smooth integral curve (closed immersion `ι`), with `ker(Cl(X) → Pic(C))`
torsion (`hker`). Let `D = closure {x}` be a prime divisor with `D ∩ C = {p₁, …, p_r}`
(distinct closed points of `C`, `r ≥ 1`) such that the group of integer relations
`{a : q Σ aᵢ[pᵢ] ∈ Im Cl(X) for some q > 0}` has rank one (`hrank`: it is contained in the `ℚ`-line
of some `a₀`). Then `C` detects linear similarity to `D`. -/
theorem detectsLinSim_of_rank_one {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (ι : C ⟶ X) [IsClosedImmersion ι]
    [SmoothOfRelativeDimension 1 (ι ≫ f)] (hCV : Set.range ι ⊆ V)
    (hker : ∀ y : V.toScheme.picardGroup,
      Stacks.SheafOfModules.pullbackPicardHom
        (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV)) y = 0 →
      ∃ n : ℕ, 0 < n ∧ n • y = 0)
    (x : CodimOne X) (r : ℕ) (hr : 0 < r) (pts : Fin r → CodimOne C)
    (hinj : Function.Injective pts)
    (hpts : closure {x.1} ∩ Set.range ι = ι '' Set.range fun i => (pts i).1)
    (hrank : ∃ a₀ : Fin r → ℤ, ∀ a : Fin r → ℤ,
      (∃ q : ℕ, 0 < q ∧ (q : ℤ) • ∑ i, a i • ptClass (pts i) ∈
        ImCl V (IsOpenImmersion.lift V.ι ι (by rw [Scheme.Opens.range_ι]; exact hCV))) →
      ∃ c q' : ℤ, q' ≠ 0 ∧ q' • a = c • a₀) :
    DetectsLinSim (Set.range ι) x :=
  KLOS.Lsim.detectsLinSim_of_rank_one_aux hX V hV ι hCV hker x r hr pts hinj hpts hrank

end

end KLOS

end
