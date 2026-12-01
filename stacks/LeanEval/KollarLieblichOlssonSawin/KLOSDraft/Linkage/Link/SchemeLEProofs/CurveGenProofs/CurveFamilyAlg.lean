module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyAlgGF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyAlgSetup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyAlgTrdeg

set_option maxSynthPendingDepth 3

/-!
# The algebra of the generic hyperplane section of an affine curve

Let `B` be a finitely generated `k`-domain of transcendence degree one (the coordinate ring of an
affine chart of a curve), `b₀, b₁, …, bₙ ∈ B` with some `b_j = 1` (the chart is trivialised by the
section `e_j`).  Consider the elements `b_a = b₀ + Σ aᵢ bᵢ ∈ B` for `a ∈ kⁿ`.  Suppose that the
family `b_a` is never generically a unit.  Then there is an irreducible `Φ ∈ k[T₁,…,Tₙ][X]` of positive
degree and `G ≠ 0` in `k[T]` such that `V(b_a) ⊂ Spec B` is a single point whenever `G(a) ≠ 0` and
`Φ(a, X)` is irreducible.

Proof (not yet formalized).  Put `A = B[T_i : i ≠ j]` (a polynomial ring over `B`) and
`ψ : k[T] → A`, `T_i ↦ T_i (i ≠ j)`, `T_j ↦ −(b₀ + Σ_{i≠j} bᵢ Tᵢ)`.  The hypothesis says
`ker ψ = 0`: if `h = q·(b_T)` in `B[T]` then `h(a) = q(a)·b_a`, so `h(a) ≠ 0` forces `b_a` to be a unit.
As `trdeg_k Frac A = 1 + (n − 1) = n`, `Frac A` is a finite separable (char 0) extension of
`k(T)`; take a primitive element `x ∈ A`, and `Φ ∈ k[T][X]` its (primitive, hence irreducible by
Gauss) minimal polynomial.  Spreading out: for some `g ≠ 0` (clearing denominators of the
coordinates of finitely many generators of `A` in the basis `1, x, …, x^{d−1}` and of the leading
coefficient of `Φ`), `A_g = k[T]_g[x] ≅ k[T]_g[X]/(Φ)`.  Specializing `T ↦ a` with `g(a) ≠ 0`:
`B/(b_a) ≅ A_g ⊗ k(a) ≅ k[X]/(Φ(a, X))`, a field when `Φ(a, X)` is irreducible, so `(b_a)` is a
maximal ideal and `V(b_a)` is a single point.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Link.SLE.Gen

/-- **Algebraic leaf.**  See the module docstring. -/
theorem exists_irreducible_poly_of_family {k : Type u} [Field k] [CharZero k] {B : Type u}
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (htr : Algebra.trdeg k (FractionRing B) = 1) {n : ℕ} (b₀ : B) (b : Fin n → B) (j : Fin n)
    (hj : b j = 1)
    (hnu : ∀ h : MvPolynomial (Fin n) k, h ≠ 0 →
      ∃ a : Fin n → k, MvPolynomial.eval a h ≠ 0 ∧ ¬ IsUnit (b₀ + ∑ i, a i • b i)) :
    ∃ (Φ : Polynomial (MvPolynomial (Fin n) k)) (G : MvPolynomial (Fin n) k),
      Irreducible Φ ∧ 0 < Φ.natDegree ∧ G ≠ 0 ∧
      ∀ a : Fin n → k, MvPolynomial.eval a G ≠ 0 →
        Irreducible (Φ.map (MvPolynomial.eval a)) →
        ∃ p : PrimeSpectrum B, {q : PrimeSpectrum B | b₀ + ∑ i, a i • b i ∈ q.asIdeal} = {p} := by
  classical
  letI := psiAlgebra (k := k) j b₀ b
  have hinj : Function.Injective (psi (k := k) j b₀ b) := psi_injective j b₀ b hj hnu
  haveI : FaithfulSMul (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI := psi_finiteType (k := k) j b₀ b
  haveI := psi_isAlgebraic htr j b₀ b hinj
  obtain ⟨Φ, g, hΦ, hd, hg, hfib⟩ := exists_irreducible_poly_fibre_field
    (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B)
  refine ⟨Φ, g, hΦ, hd, hg, fun a ha hirr => ?_⟩
  let m : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (MvPolynomial.eval a)
  have hsurj : Function.Surjective (MvPolynomial.eval a : MvPolynomial (Fin n) k →+* k) :=
    fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  have hmax : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hgm : g ∉ m := by
    intro h; exact ha (RingHom.mem_ker.mp h)
  have hΦm : Irreducible (Φ.map (Ideal.Quotient.mk m)) := by
    let φ := RingHom.quotientKerEquivOfSurjective hsurj
    have hcomp : (φ : _ →+* k).comp (Ideal.Quotient.mk m) = MvPolynomial.eval a := by
      refine RingHom.ext fun x => ?_
      simp [φ, m]
    have : Φ.map (MvPolynomial.eval a) = (Polynomial.mapEquiv φ) (Φ.map (Ideal.Quotient.mk m)) := by
      change Φ.map (MvPolynomial.eval a) = (Φ.map (Ideal.Quotient.mk m)).map (φ : _ →+* k)
      rw [Polynomial.map_map, hcomp]
    rw [this] at hirr
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ)).mp hirr
  have hfield := hfib m hmax hgm hΦm
  obtain ⟨e⟩ := exists_ringEquiv_fibre (k := k) j b₀ b hj a
  have hfield' : IsField (MvPolynomial (OtherIdx j) B ⧸ fibreIdeal (k := k) j b₀ b a) := hfield
  have hF : IsField (B ⧸ Ideal.span {zetaElt b₀ b a}) :=
    MulEquiv.isField hfield' e.toMulEquiv
  have hM : (Ideal.span {zetaElt b₀ b a}).IsMaximal := Ideal.Quotient.maximal_of_isField _ hF
  refine ⟨⟨_, hM.isPrime⟩, ?_⟩
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hle : Ideal.span {zetaElt b₀ b a} ≤ q.asIdeal := by
      rw [Ideal.span_le]; simpa [zetaElt] using hq
    exact PrimeSpectrum.ext (hM.eq_of_le q.isPrime.ne_top hle).symm
  · rintro rfl
    exact Ideal.subset_span rfl

end KLOS.Link.SLE.Gen

end
