module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RelativePrincipalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain

set_option maxSynthPendingDepth 3

/-!
# Orbit unfolding over the principal domain (generic)

If the effective principal group `group N` acts on a countable-sum index type `X` compatibly with a family of
functions `a x : ℍ → ℂ` and a `group N`-invariant `F`, then
`∑'_x ∫_{domain N} conj F · a x` vanishes as soon as every *stabilizer-domain period*
`∫_{domain (group N) (stabilizer x)} conj F · a x` does (generic form of
`TernaryThetaOrbitPeriods.coefficient_orbits`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OrbitUnfolding
open UpperHalfPlane MeasureTheory TernaryThetaPrincipalDomain

variable {N : ℕ} {X : Type*} [MulAction (group N) X]

/-- The orbit point attached to a coset of the stabilizer. -/
def cosetPoint (x : X) : group N ⧸ MulAction.stabilizer (group N) x → X :=
  MulAction.ofQuotientStabilizer (group N) x

lemma cosetPoint_out (x : X) (i : group N ⧸ MulAction.stabilizer (group N) x) :
    cosetPoint (N := N) x i = Quotient.out i • x := by
  conv_lhs => rw [←Quotient.out_eq' i]
  exact MulAction.ofQuotientStabilizer_mk _ _ _

lemma cosetPoint_injective (x : X) : Function.Injective (cosetPoint (N := N) x) :=
  MulAction.injective_ofQuotientStabilizer (group N) x

variable (F : ℍ → ℂ) (a : X → ℍ → ℂ)
  (hF : ∀ (g : group N) (z : ℍ), F (g • z) = F z)
  (ha : ∀ (g : group N) (x : X) (z : ℍ), a (g • x) (g • z) = a x z)

include hF ha in
lemma pairing_covariance (g : group N) (x : X) (z : ℍ) :
    star (F (g⁻¹ • z)) * a x (g⁻¹ • z) = star (F z) * a (g • x) z := by
  rw [hF, ← ha g x (g⁻¹ • z), smul_inv_smul]

variable (hint : ∀ x, IntegrableOn (fun z => star (F z) * a x z) (domain N))
  (hsum : Summable fun x => ∫ z in domain N, ‖star (F z) * a x z‖)

include hF ha hint hsum in
/-- Unfolding of the stabilizer-domain period into the sum of the principal-domain periods over the orbit. -/
lemma stabilizer_period (x : X) :
    IntegrableOn (fun z => star (F z) * a x z)
      (RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) x)) ∧
    (∫ z in RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) x),
        star (F z) * a x z) =
      ∑' i : group N ⧸ MulAction.stabilizer (group N) x,
        ∫ z in domain N, star (F z) * a (cosetPoint (N := N) x i) z := by
  have he (i : group N ⧸ MulAction.stabilizer (group N) x) (z : ℍ) :
      star (F ((Quotient.out i)⁻¹ • z)) * a x ((Quotient.out i)⁻¹ • z) =
        star (F z) * a (cosetPoint (N := N) x i) z := by
    rw [cosetPoint_out]
    exact pairing_covariance F a hF ha _ x z
  have hh := RelativePrincipalDomain.unfold_integral (group N) (MulAction.stabilizer (group N) x)
    (fun z => star (F z) * a x z)
    (fun i => by simpa only [he, domain, IntegrableOn] using hint (cosetPoint (N := N) x i))
    (by
      have h := hsum.comp_injective (cosetPoint_injective (N := N) x)
      simp only [he, domain]
      exact h)
  simpa only [he, domain] using hh

include hF ha hint hsum in
/-- **Orbit unfolding.**  If all stabilizer-domain periods vanish, so does the total sum of the
principal-domain periods. -/
theorem tsum_domain_integral_eq_zero
    (hzero : ∀ x, ∫ z in RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) x),
      star (F z) * a x z = 0) :
    ∑' x, ∫ z in domain N, star (F z) * a x z = 0 := by
  let e : X ≃ Σ o : MulAction.orbitRel.Quotient (group N) X,
      group N ⧸ MulAction.stabilizer (group N) o.out :=
    MulAction.selfEquivSigmaOrbitsQuotientStabilizer (group N) X
  have he (o : MulAction.orbitRel.Quotient (group N) X)
      (i : group N ⧸ MulAction.stabilizer (group N) o.out) : e.symm ⟨o, i⟩ = cosetPoint (N := N) o.out i := rfl
  have hs := hsum.comp_injective e.symm.injective
  rw [← e.symm.tsum_eq (fun x => ∫ z in domain N, star (F z) * a x z)]
  calc ∑' p, ∫ z in domain N, star (F z) * a (e.symm p) z
      = ∑' o : MulAction.orbitRel.Quotient (group N) X,
          ∑' i : group N ⧸ MulAction.stabilizer (group N) o.out,
            ∫ z in domain N, star (F z) * a (e.symm ⟨o, i⟩) z := by
        simpa only [Function.comp_apply] using
          (hs.of_norm_bounded fun p => norm_integral_le_integral_norm _).tsum_sigma
    _ = 0 := by
        refine (tsum_congr fun o => ?_).trans tsum_zero
        simp_rw [he]
        rw [← (stabilizer_period F a hF ha hint hsum o.out).2]
        exact hzero _

end DirichletWeylBound.OrbitUnfolding
