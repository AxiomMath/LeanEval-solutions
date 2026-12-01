module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FiniteKernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceAbstract
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# D5a: constant pairs (definitions) (see `blueprint/B-descent.md`, §6)

`k` algebraically closed of characteristic zero, `U` an integral `k`-scheme of finite type (in the
application an open subscheme of `ℙ^m_k`), `𝒥 → U` an abelian scheme.  A *constant pair* is an
abelian variety `B/k` with a homomorphism of `U`-group schemes `τ : B ×_k U ⟶ 𝒥` whose kernel is
finite over a dense open of `U`.  `exists_chow_trace`: there is a maximal one, i.e. every other
constant pair factors through it up to isogeny.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The base change `B ×_k U` of an abelian variety, as a `U`-scheme. -/
abbrev constOver (U : Over (Spec (.of k))) (B : Over (Spec (.of k))) : Over U.left :=
  (Over.pullback U.hom).obj B

instance (U : Over (Spec (.of k))) (B : Over (Spec (.of k))) [GrpObj B] :
    GrpObj (constOver U B) :=
  ((Over.pullback U.hom).mapGrp.obj (.mk B)).grp

/-- A homomorphism `τ : B ×_k U ⟶ 𝒥` of `U`-group schemes has finite kernel over the generic
point of `U`; equivalently (the source being proper with `τ` a homomorphism of abelian schemes
generically) `τ` is a finite morphism over some nonempty open `W ⊆ U`. -/
def FiniteGenericKernel {U : Over (Spec (.of k))} {B : Over (Spec (.of k))} [GrpObj B]
    {𝒥 : Over U.left} [GrpObj 𝒥] (τ : constOver U B ⟶ 𝒥) : Prop :=
  ∃ W : U.left.Opens, Nonempty W ∧ IsFinite (τ.left ∣_ (𝒥.hom ⁻¹ᵁ W))

/-- A *constant pair* in `𝒥`: an abelian variety `B/k` and a homomorphism `τ : B ×_k U ⟶ 𝒥` of
`U`-group schemes with finite generic kernel. -/
structure IsConstantPair (U : Over (Spec (.of k))) (𝒥 : Over U.left) [GrpObj 𝒥]
    (B : Over (Spec (.of k))) [GrpObj B] (τ : constOver U B ⟶ 𝒥) : Prop where
  abelianVariety : IsAbelianVariety k B
  isMonHom : IsMonHom τ
  finiteGenericKernel : FiniteGenericKernel τ

/-- A constant pair `(B, τ)` is *maximal* if every constant pair `(B', τ')` factors through it up
to isogeny: `τ' ^ n = (h × U) ≫ τ` for some `n > 0` and some homomorphism `h : B' ⟶ B`. -/
structure IsMaxConstantPair (U : Over (Spec (.of k))) (𝒥 : Over U.left) [GrpObj 𝒥]
    (B : Over (Spec (.of k))) [GrpObj B] (τ : constOver U B ⟶ 𝒥) : Prop where
  isConstantPair : IsConstantPair U 𝒥 B τ
  factors : ∀ (B' : Over (Spec (.of k))) [GrpObj B'] (τ' : constOver U B' ⟶ 𝒥),
    IsConstantPair U 𝒥 B' τ' →
      ∃ (n : ℕ) (h : B' ⟶ B), 0 < n ∧ IsMonHom h ∧
        τ' ^ n = (Over.pullback U.hom).map h ≫ τ

/-- The type of constant pairs in `𝒥`. -/
structure CPair (U : Over (Spec (.of k))) (𝒥 : Over U.left) [GrpObj 𝒥] where
  B : Over (Spec (.of k))
  [grp : GrpObj B]
  τ : constOver U B ⟶ 𝒥
  isConst : IsConstantPair U 𝒥 B τ

attribute [instance] CPair.grp

/-- `p ⪯ q`: `p` factors through `q` up to isogeny. -/
def CPair.Le {U : Over (Spec (.of k))} {𝒥 : Over U.left} [GrpObj 𝒥] (p q : CPair U 𝒥) : Prop :=
  ∃ (n : ℕ) (h : p.B ⟶ q.B), 0 < n ∧ IsMonHom h ∧
    p.τ ^ n = (Over.pullback U.hom).map h ≫ q.τ

theorem CPair.Le.trans {U : Over (Spec (.of k))} {𝒥 : Over U.left} [GrpObj 𝒥]
    {p q r : CPair U 𝒥} (h₁ : p.Le q) (h₂ : q.Le r) : p.Le r := by
  obtain ⟨n, h, hn, hh, e₁⟩ := h₁
  obtain ⟨m, h', hm, hh', e₂⟩ := h₂
  refine ⟨n * m, h ≫ h', Nat.mul_pos hn hm, inferInstance, ?_⟩
  rw [pow_mul, e₁, ← MonObj.comp_pow, e₂, Functor.map_comp, Category.assoc]

end KLOS.Descent

end
