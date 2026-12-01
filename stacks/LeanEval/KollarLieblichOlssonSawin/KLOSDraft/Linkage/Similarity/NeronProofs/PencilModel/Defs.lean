module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes

set_option maxSynthPendingDepth 3

/-!
# `PencilModel`: the data produced by the geometry of the graph closure  (`blueprint/B-descent.md` §1.2)

`GraphModel` is the `k`-model part (spreading out, `Setting`, fibres), `PencilModel` adds the
`Pic`-computation (classes `Eᵢ`, matrix `M`, relations).  See `DescentWire.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- The member `C_u` as a closed subscheme (abbreviation). -/
abbrev pencilZ (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (u : K) (gS : S ⟶ Spec (.of K)) :=
  Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)

/-- The inclusion `C_u ⟶ V` of a member lying in the open `V`. -/
def memberToV (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (V : S.Opens) (u : K)
    (h : Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V) :
    pencilMember L s₀ s₁ u gS ⟶ V.toScheme :=
  IsOpenImmersion.lift V.ι (pencilZ L s₀ s₁ u gS).subschemeι
    (by rw [Scheme.Opens.range_ι]; exact h)

end

section Model

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- **The k-model of the graph closure of a pencil** (book 8.4.7, steps (a)–(c)): `k ⊆ K` finitely
generated over `ℚ`, a `Setting k U T j π`, the identification `e` of the base change `T_K` with the
part `W = Γ|_{U₀}` of the graph closure over an open `U₀ ⊆ 𝔸¹_K` (`Graph.lean`), the projection
`π₁ : T_K ⟶ V`, the injective parameter map `par : U(k) → G`, the inclusions `ψ u` of the fibres
`C_{par u} ≅ T_{u,K} ⟶ T_K`.  Extra fields record what the `Cl`-computation needs: `W ⟶ 𝔸¹_K` is
smooth, and `U₀` removes every member containing a `B_j`. -/
structure GraphModel (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (r : ℕ)
    (p : Fin r → S) (V : S.Opens) (G : Set K) (J : Type) [Fintype J] (B : J → CodimOne S)
    (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V) where
  k : Type u
  [instField : Field k]
  [instAlg : Algebra k K]
  [instChar : CharZero k]
  fg : Algebra.EssFiniteType ℚ k
  U : Scheme.{u}
  T : Scheme.{u}
  j : U ⟶ P1 k
  π : T ⟶ U
  setting : Setting k U T j π
  par : RatPt (j ≫ P1.toSpec k) → K
  par_injective : Function.Injective par
  par_mem : ∀ u, par u ∈ G
  π₁ : KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K ⟶ V.toScheme
  ψ : ∀ u, pencilMember L s₀ s₁ (par u) gS ⟶ KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K
  ψ_fibre : ∀ u : RatPt (j ≫ P1.toSpec k), ∃ e : pencilMember L s₀ s₁ (par u) gS ≅
      KLOS.Descent.fibreK π u.1 K,
    ψ u = e.hom ≫ KLOS.Descent.fibreKι (j ≫ P1.toSpec k) π u.1 u.2 K
  ψ_π₁ : ∀ u, ψ u ≫ π₁ = memberToV L s₀ s₁ V (par u) (hG _ (par_mem u)).2.2.2
  Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens
  e : KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K ≅ graphOver L s₀ s₁ gS Uo
  π₁_e : π₁ ≫ V.ι = e.hom ≫ graphOverToS L s₀ s₁ gS Uo
  par_coord : ∀ u, (ψ u ≫ e.hom ≫ graphOverToLine L s₀ s₁ gS Uo).appTop
    (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      algebraMapΓ ((pencilZ L s₀ s₁ (par u) gS).subschemeι ≫ gS) (par u)
  smooth_W : SmoothOfRelativeDimension 1 (graphOverToLine L s₀ s₁ gS Uo)
  avoid_B : ∀ jj (w : graphOver L s₀ s₁ gS Uo), graphOverToS L s₀ s₁ gS Uo w ≠ (B jj).1

/-- **Geometry of the graph closure of a pencil, with the `Pic`-computation** (book 8.4.7, steps (a)–(d); proved in
`exists_pencilModel`).  See the module docstring.  Fields:
* `k ⊆ K` f.g. over `ℚ`, `Setting k U T j π` for `T = Γ_U → U ⊊ ℙ¹_k` (smooth locus of the graph
  closure, shrunk by a rational point);
* `par`: the injective parameter map `U(k) → K`, landing in `G`;
* `π₁ : T_K ⟶ V` the first projection, `E i` the class of `{p_i} × U`, `M` the multiplicity
  matrix; `ψ u : C_{par u} ≅ T_{u,K} ⟶ T_K` the inclusion of the fibre, with `ψ u ≫ π₁` the
  inclusion `C_u ⟶ V`;
* `point_class`: `E_i|_{C_u} = [p_i(u)]`;  `M_eq`: `M_ij = i_{p_i(u)}(B_j, C_u)`;
* `rel`, `rel_complete`: the structure of `Pic(T_K) = Cl(T_{U,K})` (book step (d)). -/
structure PencilModel (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (r : ℕ)
    (p : Fin r → S) (V : S.Opens) (G : Set K) (J : Type) [Fintype J] (B : J → CodimOne S)
    (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V)
    extends GraphModel L s₀ s₁ gS r p V G J B hG where
  E : Fin r → (KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K).picardGroup
  M : Fin r → J → ℕ
  point_class : ∀ (u : RatPt (j ≫ P1.toSpec k)) (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (par u) gS)),
    (∀ i, (pencilZ L s₀ s₁ (par u) gS).subschemeι (pu i).1 = p i) → ∀ i,
      haveI := (hG _ (par_mem u)).1
      haveI := (hG _ (par_mem u)).2.1
      picardToWeilDivisorClassGroup (pencilMember L s₀ s₁ (par u) gS)
        (pullbackPicardHom (ψ u) (E i)) = ptClass (pu i)
  M_eq : ∀ (u : RatPt (j ≫ P1.toSpec k)) (pu : Fin r → CodimOne (pencilMember L s₀ s₁ (par u) gS)),
    (∀ i, (pencilZ L s₀ s₁ (par u) gS).subschemeι (pu i).1 = p i) → ∀ i j,
      M i j = (intersMult (pencilZ L s₀ s₁ (par u) gS).subschemeι (pu i).1 (B j).1).toNat
  rel : ∀ j, ∃ y : V.toScheme.picardGroup, pullbackPicardHom π₁ y = ∑ i, M i j • E i
  rel_complete : ∀ (y : V.toScheme.picardGroup) (c : Fin r → ℤ),
    pullbackPicardHom π₁ y + ∑ i, c i • E i = 0 → ∃ n : J → ℚ, ∀ i, (c i : ℚ) = ∑ j, n j * (M i j : ℚ)


end Model

end KLOS.Lsim

end
