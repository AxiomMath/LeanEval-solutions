module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.DescentLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxAssemblyMain

set_option maxSynthPendingDepth 3

/-!
# Conic proof: the descended function field is a conic (assembly of the leaf lemmas)
-/

@[expose] public noncomputable section

namespace KLOS.Conic

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k']

/-- **Core descent.**  If `Gal(k'/k)` acts on `k'(X)` (extending its action on constants) and the fixed
field `F'` contains a nonconstant element, then `F' = k(x, y)` with `a x² + b y² = 1`, `x`
transcendental over `k`.

Proof: `R ∈ F'` nonconstant; `S = R'·P₂` is `G`-stable of dimension `3` (`S_stable`, `finrank_S`);
`exists_fixed_basis` gives a `k'`-basis `w₀,w₁,w₂ ∈ F'` of `S`; these are `k`-independent and
`k'`-independent (`linearIndependent_of_fixed`).  The six products `wᵢwⱼ` lie in `R'² · ⟨1,…,X⁴⟩`
(dimension `5`), so they satisfy a `k'`-linear relation, hence (linear disjointness again) a
`k`-linear relation `Q(w) = 0`; writing `wᵢ = R' qᵢ` with `q` a `k'`-basis of `P₂`, uniqueness of
the quadric through `(1 : X : X²)` (`B² = AC`) shows `Q` is nondegenerate (rank 3).  Diagonalise
`Q` over `k` (char ≠ 2): `a₀ v₀² + a₁ v₁² + a₂ v₂² = 0` with `vᵢ` a `k`-basis of `W = S ∩ F'`;
`x = v₀/v₂`, `y = v₁/v₂`.  `x ∉ k'` (independence over `k'`), so it is transcendental over `k`.
Finally `k'(x, y) = k'(X)` (the ratios of a basis of `P₂` generate `k'(X)`), so
`eq_fixed_of_adjoin_eq_top` gives `k(x, y) = F'`. -/
theorem conic_of_galAct [CharZero k] [FiniteDimensional k k'] [IsGalois k k'] (A : GalAct k k')
    (hnc : ∃ R ∈ A.fixed, ∀ c, R ≠ RatFunc.C c) :
    ∃ (a b : k) (x y : A.fixed), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
      IntermediateField.adjoin k {x, y} = ⊤ :=
  Assembly.conic_main A hnc

end KLOS.Conic

end
