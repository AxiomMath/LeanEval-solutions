module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.PrincipalOfPow
public import StacksFrontier.AlgebraicGeometry.Divisors.StalkLocallyPrincipal
public import StacksFrontier.AlgebraicGeometry.Divisors.IntegralLocallyPrincipal
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.PrincipalOfInvertible

set_option maxSynthPendingDepth 3

/-!
# Roots of effective Cartier divisors

On an integral locally Noetherian scheme, if the `m`-th power `D ^ m` (`m ≥ 1`) of an ideal sheaf
is an effective Cartier divisor, then so is `D`. Local principality of `D` follows from
`ideal_isPrincipal_of_pow_eq_span` (`PrincipalOfPow`).

## Main results
* `KLOS.isEffectiveCartierDivisor_of_pow` : `D ^ m` effective Cartier implies `D` effective
  Cartier.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]


variable (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
  (σ : Γ(N, ⊤)) (g : X) (m : ℕ)

/-- If `D ^ m` (`m ≥ 1`) is an effective Cartier divisor on an integral scheme, so is `D`. -/
theorem isEffectiveCartierDivisor_of_pow {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (D : Y.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    [Stacks.Divisors.IsEffectiveCartierDivisor (D ^ m)] :
    Stacks.Divisors.IsEffectiveCartierDivisor D := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have key : ∀ x : Y, ∃ (U : Y.affineOpens) (f : Γ(Y, (U : Y.Opens))), x ∈ (U : Set Y) ∧
      (D ^ m).ideal U = Ideal.span {f} ∧ f ∈ nonZeroDivisors Γ(Y, (U : Y.Opens)) :=
    Stacks.Divisors.exists_affineOpens_ideal_eq_span_of_isEffectiveCartierDivisor _ inferInstance
  have hne : ∀ (U : Y.affineOpens) (f : Γ(Y, (U : Y.Opens))) (x : Y), x ∈ (U : Set Y) →
      f ∈ nonZeroDivisors Γ(Y, (U : Y.Opens)) → f ≠ 0 := by
    intro U f x hx hf h
    have : Nonempty (U : Y.Opens) := ⟨⟨x, hx⟩⟩
    exact zero_notMem_nonZeroDivisors (h ▸ hf)
  have hD : D ≠ ⊥ := by
    intro h
    obtain ⟨U, f, hxU, hI, hf⟩ := key y
    refine hne U f y hxU hf ?_
    have : (D ^ m).ideal U = ⊥ := by
      rw [Scheme.IdealSheafData.ideal_pow, h]
      show (⊥ : Ideal Γ(Y, (U : Y.Opens))) ^ m = ⊥
      simp [hm0]
    rw [this, eq_comm, Ideal.span_singleton_eq_bot] at hI
    exact hI
  refine Stacks.Divisors.isEffectiveCartierDivisor_of_isLocallyPrincipal D hD ?_
  refine Stacks.Divisors.isLocallyPrincipal_of_forall_stalk D fun x _ => ?_
  obtain ⟨U, f, hxU, hI, hf⟩ := key x
  refine ⟨U, hxU, ?_⟩
  refine ideal_isPrincipal_of_pow_eq_span _ m hm0 ((Y.presheaf.germ U.1 x hxU).hom f) ?_ ?_
  · intro h0
    exact hne U f x hxU hf (AlgebraicGeometry.germ_injective_of_isIntegral Y x hxU
      (by simpa using h0))
  · rw [← Ideal.map_pow, show D.ideal U ^ m = Ideal.span {f} from hI, Ideal.map_span]
    simp

end KLOS

end
