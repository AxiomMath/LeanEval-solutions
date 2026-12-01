module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C of `surface_pencil_uniform`: definitions for the geometric irreducibility statements

Throughout, `Z` is a scheme over `k` (`gS : Z ⟶ Spec k`), `L` an invertible `𝒪_Z`-module and
`K'` a field extension of `k` (later: an algebraic closure).  `W = Z_{K'}` is the base change,
`bcP : W ⟶ Z` the projection, `bcQ : W ⟶ Spec K'` the structure map.

* `bcSec s` : the pull-back of a `k`-rational section `s` of `L` to a section of `bcMod L = bcP^* L`.
* `bcComb b c` : the `K'`-linear combination `Σ c_i · bcSec (b_i)` (a `K'`-rational section).
* `bcMember σ τ p` : the *geometric member* of the pencil `(σ, τ)` over a point `p ∈ ℙ¹(K')`
  (`some u ↦ [u : 1]`, the member `σ + uτ`; `none ↦ [1 : 0]`, the member `τ`).
* `bcRed b` : the *geometrically reducible locus* `R ⊂ K'^J` (coordinates w.r.t. the `k`-basis `b`).
* `CodimGE2 R` : the Zariski closure of `R` has dimension `≤ #J − 2` (via transcendence degrees of
  all prime quotients of a defining ideal).
* `IsRootPt g p` : `p ∈ ℙ¹(K')` is a zero of the binary form `g`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

section Geom

variable {Z : Scheme.{u}} {k : Type u} [Field k] (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] (L : Z.Modules)

/-- The base change `Z_{K'}`. -/
abbrev bcW : Scheme.{u} := KLOS.Bertini.baseChange gS K'

/-- The projection `Z_{K'} ⟶ Z`. -/
abbrev bcP : bcW gS K' ⟶ Z := pullback.fst gS (Spec.map (CommRingCat.ofHom (algebraMap k K')))

/-- The structure map `Z_{K'} ⟶ Spec K'`. -/
abbrev bcQ : bcW gS K' ⟶ Spec (.of K') := pullback.snd gS (Spec.map (CommRingCat.ofHom (algebraMap k K')))

/-- The pull-back `bcP^* L`. -/
abbrev bcMod : (bcW gS K').Modules := (Scheme.Modules.pullback (bcP gS K')).obj L

/-- The pull-back of a section of `L` to `Z_{K'}`. -/
def bcSec (s : Γ(L, ⊤)) : Γ(bcMod gS K' L, ⊤) := resSec (bcP gS K') L s

/-- The `K'`-linear combination `Σ c_i • bcSec (b_i)`. -/
def bcComb {J : Type} [Fintype J] (b : J → Γ(L, ⊤)) (c : J → K') : Γ(bcMod gS K' L, ⊤) :=
  ∑ i, algebraMapΓ (bcQ gS K') (c i) • bcSec gS K' L (b i)

/-- The geometric member of the pencil `(σ, τ)` at the point `p ∈ ℙ¹(K')` : `some u ↦ Z(σ + uτ)`,
`none ↦ Z(τ)` (as subsets of `Z_{K'}`). -/
def bcMember (σ τ : Γ(L, ⊤)) : Option K' → Set (bcW gS K')
  | some u => zeroSetOf (bcMod gS K' L) (bcSec gS K' L σ + algebraMapΓ (bcQ gS K') u • bcSec gS K' L τ)
  | none => zeroSetOf (bcMod gS K' L) (bcSec gS K' L τ)

/-- The geometrically reducible locus, in coordinates w.r.t. `b`: the `c ∈ K'^J` such that the zero
set of the section `Σ c_i b_i` on `Z_{K'}` is not irreducible. -/
def bcRed {J : Type} [Fintype J] (b : J → Γ(L, ⊤)) : Set (J → K') :=
  {c | ¬ IsIrreducible (zeroSetOf (bcMod gS K' L) (bcComb gS K' L b c))}

/-- `p ∈ ℙ¹(K')` is a zero of the binary form `g` (`some u = [u : 1]`, `none = [1 : 0]`). -/
def IsRootPt (g : MvPolynomial (Fin 2) k) : Option K' → Prop
  | some u => MvPolynomial.aeval (![u, 1] : Fin 2 → K') g = 0
  | none => MvPolynomial.aeval (![1, 0] : Fin 2 → K') g = 0

end Geom

section Codim

/-- The Zariski closure of `R ⊆ K'^J` has dimension `≤ #J − 2`: `R` lies in the zero set of an ideal
`I` all of whose primes `P ⊇ I` have `trdeg_{K'} K'[x]/P ≤ #J − 2`. -/
def CodimGE2 {K' : Type u} [Field K'] {J : Type} [Fintype J] (R : Set (J → K')) : Prop :=
  ∃ I : Ideal (MvPolynomial J K'), (∀ c ∈ R, ∀ p ∈ I, MvPolynomial.eval c p = 0) ∧
    ∀ P : Ideal (MvPolynomial J K'), P.IsPrime → I ≤ P →
      Algebra.trdeg K' (MvPolynomial J K' ⧸ P) + 2 ≤ (Fintype.card J : Cardinal)

end Codim

end KLOS.Lsim.Dense

end
