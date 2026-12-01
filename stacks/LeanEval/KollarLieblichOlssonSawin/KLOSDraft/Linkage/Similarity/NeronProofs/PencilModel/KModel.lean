module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Defs

set_option maxSynthPendingDepth 3

/-!
# `KModel`: the `k`-model of the graph closure of a pencil

The core of `GraphModel`: `k ⊆ K` finitely generated over `ℚ`, `Setting k U T j π`, the identifications
`U_K ≅ U₀ ⊆ 𝔸¹_K` and `T_K ≅ W = Γ|_{U₀}` (compatible with `T_K ⟶ U_K` and `W ⟶ U₀`), and the
properties of `U₀` that the `Pic`-computation needs.  The fibre data (`par`, `ψ`) of `GraphModel` is
derived from it (`KModel.toGraphModel`, `Fibre.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

section
variable {U T : Scheme.{u}} {k : Type u} [Field k] [Algebra k K]

/-- The base change `T_K ⟶ U_K` of `π`. -/
def toUK (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    KLOS.Descent.baseChangeK p π K ⟶ pullback p (KLOS.Descent.specExt k K) :=
  pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition)

/-- The `K`-point `u_K : Spec K ⟶ U_K` of a `k`-rational point `u`. -/
def ratPtK {p : U ⟶ Spec (.of k)} (u : RatPt p) :
    Spec (.of K) ⟶ pullback p (KLOS.Descent.specExt k K) :=
  pullback.lift (KLOS.Descent.specExt k K ≫ u.1) (𝟙 _) (by
    rw [Category.assoc, u.2]; simp)

end

/-- **The `k`-model of the graph closure** (see the module docstring and `GraphModel`). -/
structure KModel (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (r : ℕ)
    (p : Fin r → S) (V : S.Opens) (G : Set K) (J : Type) [Fintype J] (B : J → CodimOne S) where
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
  Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens
  eU : pullback (j ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≅ Uo.toScheme
  /-- `eU` is an isomorphism of `K`-schemes. -/
  eU_over : eU.hom ≫ Uo.ι ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) =
    pullback.snd (j ≫ P1.toSpec k) (KLOS.Descent.specExt k K)
  e : KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K ≅ graphOver L s₀ s₁ gS Uo
  e_compat : e.hom ≫ graphOverToLine L s₀ s₁ gS Uo =
    toUK (j ≫ P1.toSpec k) π K ≫ eU.hom ≫ Uo.ι
  π₁ : KLOS.Descent.baseChangeK (j ≫ P1.toSpec k) π K ⟶ V.toScheme
  π₁_e : π₁ ≫ V.ι = e.hom ≫ graphOverToS L s₀ s₁ gS Uo
  smooth_W : SmoothOfRelativeDimension 1 (graphOverToLine L s₀ s₁ gS Uo)
  avoid_B : ∀ jj (w : graphOver L s₀ s₁ gS Uo), graphOverToS L s₀ s₁ gS Uo w ≠ (B jj).1
  /-- the `K`-points of `U_K` coming from `U(k)` have parameter in `G`. -/
  rat_mem : ∀ u : RatPt (j ≫ P1.toSpec k),
    ∃ t : K, (ratPtK u ≫ eU.hom ≫ Uo.ι).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      algebraMapΓ (𝟙 (Spec (.of K))) t ∧ t ∈ G

end KLOS.Lsim

end
