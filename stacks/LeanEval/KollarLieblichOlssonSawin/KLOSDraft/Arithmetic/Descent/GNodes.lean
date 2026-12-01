module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs

set_option maxSynthPendingDepth 3

/-!
# Generalised base: the data `RelJacobianK` (port of the structure in `Nodes.lean`)

`RelJacobianK h c J L` is the relative Jacobian data of an abelian scheme `J` over the chart ring `Ab`
base changed to a field `L ⊇ k` (it depends on `R : RelJacobian h c` only through `R.J`, so `J` is a
parameter).  **Statement change w.r.t. the `k[X]_f` version:** the field `ker_torsion`
(`Φ x = 1 → x` torsion) is false for a general base curve (it needs `Pic(U)` torsion), and is
replaced by the two fields `ker_pullback` and `pullback_mem`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec.G
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)
open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- The base change `U_K = U ×_k Spec K` of a `k`-scheme `p : U ⟶ Spec k`. -/
abbrev baseChangeU (p : U ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (specExt k K)

/-- The projection `π_K : T_K ⟶ U_K`. -/
def baseChangeπ (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    baseChangeK p π K ⟶ baseChangeU p K :=
  pullback.map (π ≫ p) (specExt k K) p (specExt k K) π (𝟙 _) (𝟙 _) (by simp) (by simp)

variable {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- The relative Jacobian data of an abelian scheme `J` over `Spec Ab`, base changed to a field
`L ⊇ k`: the degree-zero classes `P0 ≤ Pic(T_L)` and `Φ : P0 → J(L ⊗ Ab)`.

* `mem_of_trivial`: a class trivial on the fibre over some `k`-point of the chart lies in `P0`;
* `vanishes`: `Φ x` specializes to `1` at every `k`-point at which `x` is trivial on the fibre;
* `ker_pullback`: if `Φ x = 1` then some positive multiple of `x` is the pullback `π_L^* y` of a class
  `y ∈ Pic(U_L)` (the kernel of `Φ` is `π^* Pic(U_L)` up to torsion; this replaces the false
  `ker_torsion`, which holds only when `Pic(U)` is torsion, e.g. `U ⊂ ℙ¹`);
* `pullback_mem`: every pullback `π_L^* y`, `y ∈ Pic(U_L)`, is trivial on all fibres, hence lies in
  `P0`, and `Φ` sends it to `1`. -/
structure RelJacobianK (_h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab)
    (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J]
    (L : Type u) [Field L] [Algebra k L] where
  P0 : AddSubgroup (baseChangeK (j ≫ cb) π L).picardGroup
  mem_of_trivial : ∀ (φ : Ab →ₐ[k] k) (x : (baseChangeK (j ≫ cb) π L).picardGroup),
    pullbackPicardHom (fibreKι (j ≫ cb) π (c.pt φ).1 (c.pt φ).2 L) x = 0 → x ∈ P0
  Φ : Multiplicative P0 →* Sec (k := k) Ab J L
  vanishes : ∀ (φ : Ab →ₐ[k] k) (x : P0),
    pullbackPicardHom (fibreKι (j ≫ cb) π (c.pt φ).1 (c.pt φ).2 L) (x : _) = 0 →
      Sp Ab J L ((Algebra.ofId k L).comp φ) (Φ (Multiplicative.ofAdd x)) = 1
  ker_pullback : ∀ x : P0, Φ (Multiplicative.ofAdd x) = 1 →
    ∃ (M : ℕ) (_ : 0 < M) (y : (baseChangeU (j ≫ cb) L).picardGroup),
      pullbackPicardHom (baseChangeπ (j ≫ cb) π L) y = M • (x : _)
  pullback_mem : ∀ y : (baseChangeU (j ≫ cb) L).picardGroup,
    ∃ hx : pullbackPicardHom (baseChangeπ (j ≫ cb) π L) y ∈ P0,
      Φ (Multiplicative.ofAdd ⟨_, hx⟩) = 1

end KLOS.Descent.G

end
