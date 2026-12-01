module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.RatDeriv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxMobius
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxArtin

set_option maxSynthPendingDepth 3

/-!
# Conic proof: Galois descent on `k'(X)` (leaf lemmas)

Setting: `k'/k` finite Galois, `A : GalAct k k'` an action of `G = Gal(k'/k)` on `k'(X)` extending the
action on constants, `F' = A.fixed`.

Mathematical plan (see `Descent.lean` for the assembly).  For a nonconstant `R ∈ F'` put
`S = R' · P₂` where `P₂ = ⟨1, X, X²⟩_{k'}` and `R' = d R/dX`.  Then `S` is `G`-stable (chain rule +
Möbius form of `τ_g X`), so by Galois descent for vector spaces `S = k' ⊗_k W`, `W = S ∩ F'`,
`dim_k W = 3`.  A `k`-basis `w` of `W` is `R' · (q_i)` for a `k'`-basis `q` of `P₂`, hence
`Q(w) = 0` for a unique (up to scalar) nondegenerate ternary quadratic form `Q` over `k`;
diagonalise to get `a x² + b y² = 1`, `x = w₀/w₂`, `y = w₁/w₂`, and `k(x, y) = F'` by degrees.
-/

@[expose] public noncomputable section

namespace KLOS.Conic

open scoped Polynomial

/-- The `k'`-span of `1, X, X²` in `k'(X)`. -/
def P2 (k' : Type*) [Field k'] : Submodule k' (RatFunc k') :=
  Submodule.span k' {1, RatFunc.X, RatFunc.X ^ 2}

namespace GalAct

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (A : GalAct k k')

/-- **Artin**: `[k'(X) : F'] = [k' : k]` (and `k'(X)/F'` is Galois with group `G`). -/
lemma finrank_fixed [FiniteDimensional k k'] [IsGalois k k'] :
    Module.finrank A.fixed (RatFunc k') = Module.finrank k k' :=
  Artin.finrank_fixed' A

lemma finiteDimensional_fixed [FiniteDimensional k k'] [IsGalois k k'] :
    FiniteDimensional A.fixed (RatFunc k') :=
  Artin.finiteDimensional_fixed A

/-- **Linear disjointness** of `F'` and `k'` over `k` inside `k'(X)` (Dedekind/trace argument):
a `k`-linearly independent family of `F'` stays `k'`-linearly independent. -/
lemma linearIndependent_of_fixed [FiniteDimensional k k'] [IsGalois k k'] {ι : Type*}
    (w : ι → A.fixed) (hw : LinearIndependent k w) :
    LinearIndependent k' (fun i => ((w i : A.fixed) : RatFunc k')) :=
  KLOS.Conic.Descent.linearIndependent_fixed A w hw

/-- **Galois descent for vector spaces** (via the dual-basis/trace identity
`v = Σ bᵢ Tr(aᵢ v)`): a `G`-stable `k'`-subspace `S` of `k'(X)` is spanned over `k'` by elements of
`F'`; moreover one can pick such elements `k'`-linearly independent. -/
lemma exists_fixed_basis [FiniteDimensional k k'] [IsGalois k k'] (S : Submodule k' (RatFunc k'))
    [FiniteDimensional k' S]
    (hS : ∀ g : k' ≃ₐ[k] k', ∀ s ∈ S, A.τ g s ∈ S) :
    ∃ (n : ℕ) (w : Fin n → A.fixed),
      LinearIndependent k' (fun i => ((w i : A.fixed) : RatFunc k')) ∧
      Submodule.span k' (Set.range fun i => ((w i : A.fixed) : RatFunc k')) = S :=
  KLOS.Conic.Descent.exists_fixed_basis' A S hS

/-- A Möbius form for `τ_g X`: `τ_g(X) · (γ X + δ) = α X + β` with `αδ − βγ ≠ 0`. -/
lemma exists_mobius (g : k' ≃ₐ[k] k') :
    ∃ α β γ δ : k', α * δ - β * γ ≠ 0 ∧
      A.τ g RatFunc.X * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) = RatFunc.C α * RatFunc.X + RatFunc.C β := by
  obtain ⟨α, β, γ, δ, h, -, e⟩ := Mobius.mobius (A.τ g) g g.surjective (A.τ_C g)
  exact ⟨α, β, γ, δ, h, e⟩

/-- The space `R' · P₂`. -/
def S (R : RatFunc k') : Submodule k' (RatFunc k') :=
  (P2 k').map (LinearMap.mulLeft k' (ratDeriv k' R))

/-- For a nonconstant `G`-invariant `R`, `S R = R' · P₂` is `G`-stable (chain rule + Möbius). -/
lemma S_stable {R : RatFunc k'} (hR : R ∈ A.fixed) (g : k' ≃ₐ[k] k') : ∀ s ∈ S R, A.τ g s ∈ S R := by
  rintro s ⟨q, hq, rfl⟩
  obtain ⟨a, b, c, rfl⟩ := (Mobius.mem_span_quad q).1 hq
  obtain ⟨α, β, γ, δ, hΔ, hm, e⟩ := Mobius.mobius (A.τ g) g g.surjective (A.τ_C g)
  obtain ⟨a₂, b₂, c₂, h⟩ := Mobius.map_deriv_mul_quad (A.τ g) g (A.τ_C g) (hR g) hΔ hm e a b c
  exact ⟨_, (Mobius.mem_span_quad _).2 ⟨a₂, b₂, c₂, rfl⟩, h.symm⟩

lemma finrank_S [CharZero k'] {R : RatFunc k'} (hR : ∀ c, R ≠ RatFunc.C c) : Module.finrank k' (S R) = 3 := by
  have hne : ratDeriv k' R ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := exists_C_eq_of_ratDeriv_eq_zero h
    exact hR c hc
  have hinj : Function.Injective (LinearMap.mulLeft k' (ratDeriv k' R)) :=
    mul_right_injective₀ hne
  rw [S, ← (Submodule.equivMapOfInjective _ hinj (P2 k')).finrank_eq]
  exact Mobius.finrank_span_quad

/-- Generation by degrees: if `M ⊆ F'` and `k'(X) = M(k')` then `M = F'`. -/
lemma eq_fixed_of_adjoin_eq_top [FiniteDimensional k k'] [IsGalois k k'] (M : IntermediateField k (RatFunc k'))
    (hM : M ≤ A.fixed)
    (hgen : IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤) : M = A.fixed :=
  Artin.eq_fixed_of_adjoin_eq_top A M hM hgen

end GalAct

end KLOS.Conic

end
