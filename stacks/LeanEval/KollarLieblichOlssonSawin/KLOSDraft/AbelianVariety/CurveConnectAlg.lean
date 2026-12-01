module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.NoetherNormalization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectAlgAux
public import Mathlib.RingTheory.KrullDimension.Field

set_option maxSynthPendingDepth 3

/-!
# C1, algebraic side (Noether normalization + lines), see `blueprint/B-AV-curveconnect.md` (node B)

For a finitely generated domain `R` over an algebraically closed field `k` and a `k`-point `w₀`,
the `k`-points `w` that lie with `w₀` on a prime `𝔭` with `dim R/𝔭 ≤ 1` are Zariski dense.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.AV

/-- **Node B.** -/
theorem exists_point_on_prime_curve {k : Type u} [Field k] [IsAlgClosed k] (R : Type u)
    [CommRing R] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R] (w₀ : R →ₐ[k] k)
    (f : R) (hf : f ≠ 0) :
    ∃ (w : R →ₐ[k] k) (𝔭 : Ideal R), 𝔭.IsPrime ∧ ringKrullDim (R ⧸ 𝔭) ≤ 1 ∧
      𝔭 ≤ RingHom.ker w₀ ∧ 𝔭 ≤ RingHom.ker w ∧ w f ≠ 0 := by
  classical
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  by_cases h0 : w₀ f ≠ 0
  · refine ⟨w₀, RingHom.ker w₀, RingHom.ker_isPrime _, ?_, le_rfl, le_rfl, h0⟩
    have hs : Function.Surjective w₀.toRingHom := fun a => ⟨algebraMap k R a, by simp⟩
    show ringKrullDim (R ⧸ RingHom.ker w₀.toRingHom) ≤ 1
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs),
      ringKrullDim_eq_zero_of_field]
    norm_num
  · push Not at h0
    letI : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
    haveI : Module.Finite (MvPolynomial (Fin s) k) R := hfin
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) R := inferInstance
    obtain ⟨c, hc, h, hch⟩ := exists_ne_zero_mem_span (k := k) (A := MvPolynomial (Fin s) k) f hf
    have hgc : g c = f * h := hch
    obtain ⟨u, hu⟩ : ∃ u : Fin s → k, MvPolynomial.eval u c ≠ 0 := by
      by_contra! H
      exact hc (MvPolynomial.funext fun x => by simpa using H x)
    have hne : w₀.comp g ≠ MvPolynomial.aeval u := by
      intro heq
      have := congrArg (fun F : MvPolynomial (Fin s) k →ₐ[k] k => F c) heq
      simp only [AlgHom.comp_apply, hgc, map_mul, h0, zero_mul, MvPolynomial.aeval_eq_eval] at this
      exact hu this.symm
    obtain ⟨w, 𝔭, hp, hdim, h1, h2, hw⟩ := exists_curve_through g hg hfin w₀ u hne
    refine ⟨w, 𝔭, hp, hdim, h1, h2, ?_⟩
    intro hwf
    have := congrArg (fun F : MvPolynomial (Fin s) k →ₐ[k] k => F c) hw
    simp only [AlgHom.comp_apply, hgc, map_mul, hwf, zero_mul] at this
    exact hu (by simpa using this.symm)


end KLOS.AV

end
