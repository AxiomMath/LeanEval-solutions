module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes

set_option maxSynthPendingDepth 3

/-!
# Claim 10.2.9: base change to `K = κ(p)` and descent of the curve (sub-statements)

`X_K := X ×_k Spec κ(p)`, `π = resPr : X_K → X`.  Since `κ(p) / k` is finite separable (char `0`),
`X_K` is again normal projective geometrically irreducible, and the structure map `Spec κ(p) → X`
lifts to a `κ(p)`-rational point `resSec` of `X_K` over `p`.  A `k`-embedding `φ : κ(p) → κ(q)`
gives a point `resPt` of `X_K` over `q`.

* `exists_curve_over_residue` (**C1**, book 10.2.7, 10.2.8 + Bertini 10.1.16 over `K` + 10.2.3):
  a general ample complete-intersection curve `W₁ ⊂ X_K` through `resSec` and `resPt` (regular at
  `resSec`, `K[W₁] = K`) such that `W₁ → X` is a closed immersion: the conjugates `W₁^σ`,
  `σ : K → k̄`, `σ ≠ 1`, are disjoint from `W₁` and `W₁ → W₁ ×_X W₁` has no extra component
  (dimension count `n > 2 = 2 dim W₁` through the Weil restriction, 10.2.7/10.2.8).
* `curve_of_descent` (**C2**, proved in `CurveDescentProof.lean`; descent of the conjugate union): the image `Z = π(W₁)` is a closed
  curve in `X` with `redSub Z ≅ W₁`, so `Γ(Z) → κ(p)` is bijective and `Z` is regular at `p`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

namespace Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The structure map `k → κ(p)`. -/
def resHom (p : X) : CommRingCat.of k ⟶ X.residueField p :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation p

/-- `X_K = X ×_k Spec κ(p)`. -/
def Xres (p : X) : Scheme.{u} := Limits.pullback f (Spec.map (resHom f p))

/-- The projection `X_K → X`. -/
def resPr (p : X) : Xres f p ⟶ X := Limits.pullback.fst _ _

/-- The structure map `X_K → Spec κ(p)`. -/
def resG (p : X) : Xres f p ⟶ Spec (X.residueField p) := Limits.pullback.snd _ _

theorem resHom_spec (p : X) : Spec.map (resHom f p) = X.fromSpecResidueField p ≫ f :=
  specMap_residueAlg p

/-- The `κ(p)`-rational point of `X_K` over `p`. -/
def resSec (p : X) : Spec (X.residueField p) ⟶ Xres f p :=
  Limits.pullback.lift (X.fromSpecResidueField p) (𝟙 _) (by rw [← resHom_spec]; simp)

/-- The point of `X_K` over `q` attached to a `k`-embedding `φ : κ(p) → κ(q)`. -/
def resPt (p q : X) (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q) :
    Spec (X.residueField q) ⟶ Xres f p :=
  Limits.pullback.lift (X.fromSpecResidueField q) (Spec.map φ) (by
    rw [← resHom_spec, ← Spec.map_comp, hφ, resHom_spec])

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- A `k`-embedding `κ(p) → κ(q)` as a morphism of rings compatible with the structure maps. -/
theorem exists_resHom_of_embeds (p q : X) (hE : ResidueEmbeds f p q) :
    ∃ φ : X.residueField p ⟶ X.residueField q, resHom f p ≫ φ = resHom f q := by
  letI := residueAlg f p
  letI := residueAlg f q
  obtain ⟨φ⟩ := hE
  refine ⟨CommRingCat.ofHom φ.toRingHom, ?_⟩
  ext r
  exact φ.commutes r

end Res

end Link

end KLOS

end
