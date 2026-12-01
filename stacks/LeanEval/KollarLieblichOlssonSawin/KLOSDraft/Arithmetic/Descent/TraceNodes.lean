module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Trace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDivisible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceTorsion
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs

set_option maxSynthPendingDepth 3

/-!
# D5b: external helper nodes (proved; see `blueprint/B-descent-LNTb.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **(N1) Spreading out** (proved, `TraceSpread.lean`: `exists_spreading_out_pts`): a section of
`𝒥` over `U_Ω` is defined over `U_R` for a smooth `k`-domain `R` with a `k`-algebra map
`ω : R → Ω`, for any `𝒥 → U` locally of finite presentation (e.g. an abelian scheme). -/
theorem exists_spreading_out [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [LocallyOfFinitePresentation J.hom]
    (s : PtsAt J (baseChangeHom (k := k) (A := A) Ω)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R) (_ : Algebra.Smooth k R)
      (ω : R →ₐ[k] Ω) (_ : Function.Injective ω)
      (s' : PtsAt J (algebraMap A (TensorProduct k A R))),
      s = PtsAt.map J (tensorMapHom (A := A) ω) (tensorMapHom_comp_algebraMap _) s' :=
  exists_spreading_out_pts J s

/-- **(N5) Divisibility** of the points of an abelian variety over an algebraically closed field
(proved in `TraceDivisible.lean`: pull back `[n]` along the point, a nonempty finite `Ω`-scheme). -/
theorem constPts_divisible (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (a : constPts B Ω) (n : ℕ) (hn : 0 < n) : ∃ a' : constPts B Ω, a' ^ n = a :=
  constPts_divisible_proof B Ω a n hn

/-- **(N6) Torsion sections descend** (proved, `TraceTorsion.lean`): an `n`-torsion section of an
abelian scheme over a smooth `k`-domain `A` (`k` algebraically closed) over `U_Ω` already comes from
`U`. Proof: `s` factors through the finite scheme `𝒥[n] = Spec 𝒜` (`[n]` finite since `n` is
invertible), and every element of `𝒜` is integral over `A`, hence lands in `A` since the integral
closure of `A` in `A ⊗_k Ω` is `A` (`integral_tensor`, evaluation at `k`-points of a finitely
generated subalgebra of `Ω`). -/
theorem torsion_sections_descend [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (s : PtsAt J (baseChangeHom (k := k) (A := A) Ω)) (n : ℕ) (hn : 0 < n) (hs : s ^ n = 1) :
    ∃ g : Sections J, s = PtsAt.ofSection J (baseChangeHom (k := k) (A := A) Ω) g :=
  torsion_sections_descend_proof Ω J s n hn hs

end KLOS.Descent

end
