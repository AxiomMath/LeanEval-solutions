module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.AlgDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.AlgFibre

set_option maxSynthPendingDepth 3

/-!
# Algebra behind `exists_hilbert_member`: Hilbert irreducibility for a one-dimensional chart

`B` is the coordinate ring of the affine chart `C ∩ D(b)` of the curve `C`, `ψ = a₁/b ∈ B` the pencil
coordinate.  For `a ∈ k` outside a Hilbert set the fibre `V(ψ + a) ⊂ Spec B` is a single point
(`Spec` of a field `k[X]/F(a, X)`, `F` the minimal polynomial of a primitive element of `Frac B / k(ψ)`).
-/

@[expose] public noncomputable section

namespace KLOS.Link.Lift.HP

/-- A nonzero nonunit of a domain over a field is transcendental (else `k[ψ]` is a field). -/
theorem transcendental_of_nonunit {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    (ψ : B) (h0 : ψ ≠ 0) (hu : ¬ IsUnit ψ) : Transcendental k ψ := by
  intro halg
  obtain ⟨r, hr, hdvd⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h0)
  exact hu (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hr).map (algebraMap k B)))

/-- **Hilbert irreducibility for a one-dimensional chart.**  `B` a finitely generated `k`-domain of
Krull dimension `≤ 1`, `ψ ∈ B` transcendental, `k` Hilbertian of characteristic `0`: for infinitely many
`a ∈ k` there is exactly one prime of `B` containing `ψ + a`.
(Proof: `Frac B` is finite separable over `k(ψ)` (transcendence degree `≤ 1`, char `0`); primitive element
`θ ∈ B` with minimal polynomial `F(ψ, X) ∈ k[ψ][X]`; after inverting some `g(ψ)`, `B_g = k[ψ]_g[θ]`
(finitely generated, same fraction field), so for `g(a) ≠ 0` and `F(a, X)` irreducible, `B_g/(ψ + a) ≅
k[X]/F(a, X)` is a field; every prime containing `ψ + a` lies in `D(g(ψ))`.) -/
theorem fibre_single {k B : Type*} [Field k] [CharZero k] (hk : KLOS.IsHilbertian k) [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] (ψ : B) (hψ : Transcendental k ψ)
    (hdim : ringKrullDim B ≤ 1) :
    {a : k | ∃! p : PrimeSpectrum B, ψ + algebraMap k B a ∈ p.asIdeal}.Infinite := by
  letI : Algebra (Polynomial k) B := (Polynomial.aeval ψ).toRingHom.toAlgebra
  haveI : IsScalarTower k (Polynomial k) B :=
    IsScalarTower.of_algebraMap_eq (fun a => by simp [RingHom.algebraMap_toAlgebra])
  have hX : algebraMap (Polynomial k) B Polynomial.X = ψ := by
    simp [RingHom.algebraMap_toAlgebra]
  haveI : FaithfulSMul (Polynomial k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hψ)
  haveI : Algebra.IsAlgebraic (Polynomial k) B := isAlgebraic_of_dim (hX ▸ hψ) hdim
  haveI : Algebra.FiniteType (Polynomial k) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) B
  have h := fibre_aux (k := k) (B := B) hk
  refine (h.image neg_injective.injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  have : ψ + algebraMap k B (-c) = algebraMap (Polynomial k) B (Polynomial.X - Polynomial.C c) := by
    simp [RingHom.algebraMap_toAlgebra, sub_eq_add_neg]
  show ∃! p : PrimeSpectrum B, ψ + algebraMap k B (-c) ∈ p.asIdeal
  rw [this]
  exact hc

end KLOS.Link.Lift.HP

end
