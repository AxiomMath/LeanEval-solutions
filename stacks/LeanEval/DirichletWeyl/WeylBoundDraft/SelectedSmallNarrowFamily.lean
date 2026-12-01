module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallPrincipalFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallNonprincipalFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallNarrowFamily
open Complex Real PhysicalProfileDyadic HOctantPoisson

/-- Actual original full compact H packets on the genuine narrow complementary selector. -/
def signed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ ρ θ : ℝ) (M K : ℕ) (σ : ℝ) : ℂ :=
  ∑v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ,∑e : Signs,
    ∑k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ,
      AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff

def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ ρ θ : ℝ) (M K : ℕ) : ℂ :=
  signed χ T Δ ρ θ M K 1+signed χ T Δ ρ θ M K (-1)

lemma signed_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T Δ σ a : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hσ : σ^2=1) (ha : 0<a)
    (ρ θ : ℝ) (M K : ℕ) :
    signed χ T Δ ρ θ M K σ=SelectedSmallPrincipalFamily.signed χ T Δ ρ θ M K σ a+
      SelectedSmallNonprincipalFamily.signed χ T Δ ρ θ M K σ a := by
  unfold signed SelectedSmallPrincipalFamily.signed SelectedSmallNonprincipalFamily.signed
  simp_rw [SelectedSmallNonprincipal.series_eq hq χ hχ hΔ hDT hσ ha ha,
    Finset.sum_add_distrib]

lemma value_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T Δ a : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (ha : 0<a) (ρ θ : ℝ) (M K : ℕ) :
    value χ T Δ ρ θ M K=SelectedSmallPrincipalFamily.value χ T Δ ρ θ M K a+
      SelectedSmallNonprincipalFamily.value χ T Δ ρ θ M K a := by
  unfold value SelectedSmallPrincipalFamily.value SelectedSmallNonprincipalFamily.value
  rw [signed_eq hq χ hχ hΔ hDT (by norm_num : (1:ℝ)^2=1) ha,
    signed_eq hq χ hχ hΔ hDT (by norm_num : (-1:ℝ)^2=1) ha]
  ring

/-- Full actual narrow complementary H family, including both signs and both dual parts,
with uniformity in the original physical cutoff K and frequency parameter M. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a : ℝ) (ha : 0<a) (ha1 : a≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀(T Δ : ℝ) (M K : ℕ),64*Real.pi≤T → 1≤Δ → Δ^2≤T →
      ‖value χ T Δ a a M K‖≤C*Δ^23*T*((q:ℝ)*T)^(35*a) := by
  obtain ⟨C,hC,hc⟩ := SelectedSmallPrincipalFamily.exists_bound a ha
  obtain ⟨D,hD,hd⟩ := SelectedSmallNonprincipalFamily.exists_bound hA hprime a ha ha1
  refine ⟨C+D,by positivity,?_⟩
  intro q _ hq χ hχ T Δ M K hT hΔ hDT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hw : Δ^21≤Δ^23 := pow_le_pow_right₀ hΔ (by norm_num)
  have he := Real.rpow_le_rpow_of_exponent_le hQ (by linarith : 34*a≤35*a)
  rw [value_eq hq χ hχ hΔ (by nlinarith : Δ≤T) ha a a M K]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ C*Δ^21*T*((q:ℝ)*T)^(35*a)+D*Δ^23*T*((q:ℝ)*T)^(34*a) :=
      add_le_add (hc q hq χ hχ T Δ M K hT hΔ hDT) (hd q hq χ hχ T Δ M K hT hΔ hDT)
    _ ≤ C*Δ^23*T*((q:ℝ)*T)^(35*a)+D*Δ^23*T*((q:ℝ)*T)^(35*a) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.SelectedSmallNarrowFamily
