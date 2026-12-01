module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareReflection
open UpperHalfPlane Complex MeasureTheory CompactQuotientL2 PoincareSeries
open ReflectionGamma0 ReflectionMatrix HyperbolicQuotient CuspidalZeroMode
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma seed_reflection (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (J • z) = seed (-n) φ z := by
  have hr : (J • z).re = -z.re := by
    change ((J • z : UpperHalfPlane) : ℂ).re = _
    rw [coe_J_smul]
    simp
  have hi : (J • z).im = z.im := by
    change ((J • z : UpperHalfPlane) : ℂ).im = _
    rw [coe_J_smul]
    simp
  simp only [seed, hr, hi, Complex.ofReal_neg, Int.cast_neg]
  congr 2
  ring

lemma coset_gamma_eq {g h : CongruenceSubgroup.Gamma0 q} (he : coset g = coset h) :
    coset (gamma g) = coset (gamma h) := by
  apply (coset_eq_iff _ _).mpr
  rcases (coset_eq_iff g h).mp he with he | he
  · left
    ext j
    have hj := congrFun he j
    fin_cases j <;> simpa [gamma, sl] using hj
  · right
    ext j
    have hj := congrFun he j
    fin_cases j
    · simpa [gamma, sl] using congrArg Neg.neg hj
    · simpa [gamma, sl] using hj

/-- Reflection reindexes the actual infinity cosets, preserving the character weight. -/
def cosetEquiv : LeftCoset q ≃ LeftCoset q where
  toFun := Quotient.map' gamma (fun g h he => Quotient.exact (coset_gamma_eq (Quotient.sound he)))
  invFun := Quotient.map' gamma (fun g h he => Quotient.exact (coset_gamma_eq (Quotient.sound he)))
  left_inv x := by
    induction x using Quotient.inductionOn with | h g =>
      change coset (gamma (gamma g)) = coset g
      rw [gamma_involutive]
  right_inv x := by
    induction x using Quotient.inductionOn with | h g =>
      change coset (gamma (gamma g)) = coset g
      rw [gamma_involutive]

lemma term_reflection (n : ℤ) (φ : ℝ → ℂ) (x : LeftCoset q) (z : UpperHalfPlane) :
    term χ n φ x (J • z) = term χ (-n) φ (cosetEquiv x) z := by
  induction x using Quotient.inductionOn with | h g =>
    change matrixTerm χ n φ g (J • z) = matrixTerm χ (-n) φ (gamma g) z
    unfold matrixTerm
    rw [nebentypus_gamma]
    have he := (gamma_smul (gamma g) z).symm
    rw [gamma_involutive] at he
    change g.val • (J • z) = J • ((gamma g).val • z) at he
    rw [he, seed_reflection]

lemma series_reflection (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series χ n φ (J • z) = series χ (-n) φ z := by
  simp only [series, term_reflection]
  exact (cosetEquiv (q := q)).tsum_eq _

lemma representative_poincare (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b) :
    representative χ (PoincareDomainL2.value χ n φ hφ ha hs) =ᵐ[volume] series χ n φ := by
  apply (EquivariantDomainL2.ae_domain_iff (EffectiveNebentypus.character χ)
    (representative_automorphic χ _) (PoincareDomainL2.automorphic χ n φ)).mp
  exact (representative_ae_domain χ _).trans (PoincareDomainL2.value_ae χ n φ hφ ha hs)

/-- The actual reflection sends positive or negative frequency to its literal opposite, with no seed conjugation. -/
lemma operator_value (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b) :
    OriginalReflection.operator χ (PoincareDomainL2.value χ n φ hφ ha hs) =
      PoincareDomainL2.value χ (-n) φ hφ ha hs := by
  have h := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp
    (representative_poincare χ n φ hφ ha hs)
  apply Lp.ext
  filter_upwards [OriginalReflection.value_ae χ (PoincareDomainL2.value χ n φ hφ ha hs),
    h.filter_mono (ae_mono Measure.restrict_le_self),
    PoincareDomainL2.value_ae χ (-n) φ hφ ha hs] with z hr hz hp
  change (OriginalReflection.value χ (PoincareDomainL2.value χ n φ hφ ha hs)) z = _
  rw [hr, hp]
  exact hz.trans (series_reflection χ n φ z)

end DirichletWeylBound.OriginalPoincareReflection
