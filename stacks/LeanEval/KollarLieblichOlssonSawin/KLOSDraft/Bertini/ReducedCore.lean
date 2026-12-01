module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreDescentGeom

set_option maxSynthPendingDepth 3

/-!
# The algebraic core of Bertini's theorem for geometric reducedness

Let `F` be an algebraically closed field, `R` a reduced `F`-algebra of finite type, and `g : ι → R`
a family with `g j` a unit such that `Spec R → 𝔸^N_F`, `uᵢ = gᵢ/gⱼ`, is formally unramified
(`KLOS.ChartUnramified`).  For any field `K ⊇ F` and `F`-algebraically independent `x : ι → K` the
"generic hyperplane section" `(K ⊗ R)/(∑ xᵢ ⊗ gᵢ)` is reduced.

## Mathematical proof (the route to follow)

Reductions.  Multiplying by the unit `1 ⊗ gⱼ⁻¹` we may assume `gⱼ = 1`, `gᵢ = uᵢ`.  Let `K₀ = F(x)`
and `P` the perfect closure of `K₀` in an algebraic closure of `K`.  `K ⊗_F R/(t)` is a base change of
`K₀ ⊗_F R/(t)` along `K₀ → K`; since `F` is perfect, `M₀ := K₀⊗R/(t)` is geometrically reduced as soon
as `P ⊗_{K₀} M₀` is reduced (Mathlib `Algebra.isGeometricallyReduced_field_iff`, and the
StacksDraft `Algebra.IsGeometricallyIntegral`/`geometricallyReducedFibreLocus` API;
`IsReduced.tensorProduct_of_flat_of_forall_fg`).  `P = ⋃ₑ F(x^{1/q})`, `q = pᵉ`, because `F` is
perfect, and `F(x^{1/q}) ⊗_F R/(∑ xᵢ⊗uᵢ)` is the localization at `F[z]∖0` of
`Q_q := R[z₀,…,z_N]/(∑ zᵢ^q uᵢ)`, `z = x^{1/q}`.  Hence it suffices to prove (**Q**) for each
`q = pᵉ` (`q = 1` in characteristic `0`): *every nilpotent element of `Q_q` is killed by a nonzero
polynomial `s ∈ F[z]`.*

Proof of (**Q**).  Take `gⱼ = 1`.  Then `Q_q ≅ R[z_{≠j}][z_j]/(z_j^q + c)`, `c = ∑_{i≠j} uᵢ zᵢ^q`, is a
free module over `S₀ := R[z_{≠j}]` with basis `z_j^a` (`a < q`).  Embed `R ↪ ∏_ζ κ(ζ)` (`ζ` minimal
primes, `R` reduced Noetherian).  The monic polynomial `z_j^q + c` has no zero divisors in the
degree argument, so `Q_q ↪ ∏_ζ Frac(κ(ζ)[z_{≠j}])[X]/(X^q + c_ζ)` after localizing at the nonzero
polynomials of `F[z_{≠j}]`.  Each factor is a field provided `c_ζ ∉ Frac(κ(ζ)[z_{≠j}])^p`; by
unique factorization in `κ(ζ)[z_{≠j}]` this holds iff not all `ū_i ∈ κ(ζ)^p`.  By unramifiedness
`κ(ζ)/F(ū)` is finite separable (`Algebra.FormallyUnramified.iff_isSeparable`), so if all
`ū_i ∈ κ(ζ)^p` then `κ(ζ)` is perfect, hence (finitely generated over `F`) algebraic over `F`, hence
`= F`.  In that last case the factor is `E[X]/(X + ℓ')^q` with `ℓ' = ∑ ū_i^{1/q} z_i ∈ F[z]` and the
nonzero polynomial `z_j + ℓ'` kills it after localization.  (A zero-dimensional component of
`Spec R` is thus harmless: there the hyperplane section is empty for generic `ℓ`.)

## Implementation

The formal proof takes `K₀ = 𝔽 := Frac F[X]`, made into a subfield of `K` by `Xᵢ ↦ xᵢ`, and skips
the reduction to `gⱼ = 1`.  `KLOSDraft.Bertini.ReducedCoreDescentBC` does the base change of the
hyperplane ring, and `ReducedCoreDescentLoc` proves reducedness over `F(z)` from (**Q**).
`ReducedCoreDescentPerf` builds the root fields `Eₙ = F(X^{1/pⁿ}) ⊆ K̄`, and
`ReducedCoreDescentGeom` handles the perfect closure, using Stacks 030V
(`Algebra.isGeometricallyReduced_tfae`).
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct

theorem generic_hyperplane_isReduced
    {F : Type u} [Field F] [IsAlgClosed F] {R : Type u} [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] [IsReduced R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified F g j hj)
    {K : Type u} [Field K] [Algebra F K] (x : ι → K) (hx : AlgebraicIndependent F x) :
    IsReduced ((K ⊗[F] R) ⧸ Ideal.span {∑ i, x i ⊗ₜ[F] g i}) := by
  have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] K) := hx
  let φ : FractionRing (MvPolynomial ι F) →ₐ[F] K :=
    IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι F)) hinj
  letI : Algebra (FractionRing (MvPolynomial ι F)) K := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F (FractionRing (MvPolynomial ι F)) K :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have h := isReduced_tensor_generic_hyperplane g j hj hu K
  rw [isReduced_hyperplane_baseChange_iff] at h
  have hx' : (∑ i, algebraMap (FractionRing (MvPolynomial ι F)) K
      (algebraMap (MvPolynomial ι F) _ (MvPolynomial.X i)) ⊗ₜ[F] g i) = ∑ i, x i ⊗ₜ[F] g i :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      change φ _ = _
      rw [show φ = IsFractionRing.liftAlgHom hinj from rfl, IsFractionRing.liftAlgHom_apply,
        IsFractionRing.lift_algebraMap]
      exact MvPolynomial.aeval_X x i
  rwa [hx'] at h

end KLOS

end
