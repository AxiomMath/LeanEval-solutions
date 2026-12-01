module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedTestForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicDirichletForm
open HyperbolicQuotient CompactPoincareSeries CompactQuotientL2
open WeightedCompactPoincare WeightedQuotientEnergy WeightedGradientL2 WeightedTestForm
open MeasureTheory Complex Filter
open scoped Topology ComplexConjugate
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- A representative is chosen only after its independence has been proved. -/
def representative (f : testDomain ρ hρ) : SmoothSeed := Classical.choose f.property

theorem value_representative (f : testDomain ρ hρ) : value ρ hρ (representative ρ hρ f) = f.val :=
  Classical.choose_spec f.property

/-- The genuine weak gradient on the dense quotient test subspace, independent of seed choice. -/
def domainGradient : testDomain ρ hρ →ₗ[ℂ] GradientSpace q where
  toFun f := gradient ρ hρ (representative ρ hρ f)
  map_add' f g := by
    rw [← gradient_add]
    apply gradient_eq_of_value_eq
    rw [value_representative, value_add, value_representative, value_representative]
    rfl
  map_smul' c f := by
    rw [← gradient_smul]
    apply gradient_eq_of_value_eq
    rw [value_representative, value_smul, value_representative]
    rfl

/-- The exact compact Poincaré class in the dense domain. -/
def ofSeed (φ : SmoothSeed) : testDomain ρ hρ := ⟨value ρ hρ φ, ⟨φ,rfl⟩⟩

theorem domainGradient_ofSeed (φ : SmoothSeed) :
    domainGradient ρ hρ (ofSeed ρ hρ φ) = gradient ρ hρ φ := by
  apply gradient_eq_of_value_eq
  exact value_representative ρ hρ _

/-- The complex Dirichlet energy, linear in its first argument. -/
def form (f g : testDomain ρ hρ) : ℂ :=
  inner ℂ (domainGradient ρ hρ g) (domainGradient ρ hρ f)

theorem form_dxdy (φ ψ : SmoothSeed) :
    form ρ hρ (ofSeed ρ hρ φ) (ofSeed ρ hρ ψ) =
      ∫ w in UpperHalfPlane.coe '' gamma0Domain q, flatPair (wseries ρ φ.val) (wseries ρ ψ.val) w := by
  rw [form, domainGradient_ofSeed, domainGradient_ofSeed, gradient_inner]

theorem form_add_left (f g h : testDomain ρ hρ) :
    form ρ hρ (f + g) h = form ρ hρ f h + form ρ hρ g h := by
  simp only [form, map_add, inner_add_right]

theorem form_smul_left (c : ℂ) (f g : testDomain ρ hρ) :
    form ρ hρ (c • f) g = c * form ρ hρ f g := by
  simp only [form, map_smul, inner_smul_right]

theorem form_add_right (f g h : testDomain ρ hρ) :
    form ρ hρ f (g + h) = form ρ hρ f g + form ρ hρ f h := by
  simp only [form, map_add, inner_add_left]

theorem form_smul_right (c : ℂ) (f g : testDomain ρ hρ) :
    form ρ hρ f (c • g) = conj c * form ρ hρ f g := by
  simp only [form, map_smul, inner_smul_left]

theorem form_hermitian (f g : testDomain ρ hρ) : form ρ hρ f g = conj (form ρ hρ g f) :=
  (inner_conj_symm _ _).symm

theorem form_self (f : testDomain ρ hρ) :
    form ρ hρ f f = (‖domainGradient ρ hρ f‖ ^ 2 : ℝ) := by
  simpa only [form, ofReal_pow] using! inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (domainGradient ρ hρ f)

theorem form_nonnegative (f : testDomain ρ hρ) :
    (form ρ hρ f f).im = 0 ∧ 0 ≤ (form ρ hρ f f).re := by
  rw [form_self]
  simp only [ofReal_im, ofReal_re, true_and]
  positivity

theorem dense_domain [NeZero q] : Dense (testDomain ρ hρ : Set (DomainL2 q)) := by
  apply (CompactQuotientDensity.dense_tests q ρ hρ).mono
  rintro f ⟨φ, hs, hc, rfl⟩
  exact ⟨⟨φ,hs,hc⟩,rfl⟩

/-- The true gradient graph closes at zero in the actual quotient Hilbert norm. -/
theorem gradient_closable (f : ℕ → testDomain ρ hρ)
    (hv : Tendsto (fun n => (f n).val) atTop (𝓝 0))
    (hg : CauchySeq (fun n => domainGradient ρ hρ (f n))) :
    Tendsto (fun n => domainGradient ρ hρ (f n)) atTop (𝓝 0) := by
  apply WeightedGradientL2.closable ρ hρ (fun n => representative ρ hρ (f n))
  · simpa only [value_representative] using hv
  · exact hg

/-- Standard quadratic-form closability, with energy-Cauchy and L²-zero hypotheses. -/
theorem closable (f : ℕ → testDomain ρ hρ)
    (hv : Tendsto (fun n => (f n).val) atTop (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (form ρ hρ (f m - f n) (f m - f n)).re < ε) :
    Tendsto (fun n => (form ρ hρ (f n) (f n)).re) atTop (𝓝 0) := by
  have hc : CauchySeq (fun n => domainGradient ρ hρ (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := he (ε^2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [form_self, ofReal_re, map_sub] at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (domainGradient ρ hρ (f m) - domainGradient ρ hρ (f n))]
  have ht := (gradient_closable ρ hρ f hv hc).norm.pow 2
  simpa only [form_self, ofReal_re, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)] using ht

end DirichletWeylBound.AutomorphicDirichletForm
