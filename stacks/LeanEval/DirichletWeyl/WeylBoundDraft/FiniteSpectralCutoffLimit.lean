module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSpectralCutoffTrace
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteSpectralCutoffLimit
open MeasureTheory Set Filter CompactQuotientL2 OriginalCubicSpectralBasis
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The genuine finite eigenvalue cutoffs exhaust the actual common cusp basis. -/
theorem tendsto_cutoff (B : Basis χ) :
    Tendsto (fun N : ℕ => B.cutoff N (Nat.cast_nonneg N)) atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro N M hNM i hi
    exact (B.mem_cutoff _ _ _).mpr ((B.mem_cutoff _ _ _).mp hi |>.trans (by exact_mod_cast hNM))
  · intro i
    obtain ⟨N,hN⟩ := exists_nat_ge (B.lam i)
    exact ⟨N,(B.mem_cutoff _ _ _).mpr hN⟩

/-- Actual finite even cusp products converge to the full absolutely convergent series. -/
theorem tendsto_cusp (B : Basis χ) (F G : DomainL2 q) :
    Tendsto (fun N : ℕ => FiniteSpectralCutoffTrace.cusp B N (Nat.cast_nonneg N) F G) atTop
      (𝓝 (∑'j,OriginalEvenBilinear.cuspProduct B F G j)) := by
  have ht := (OriginalEvenBilinear.summable_norm B F G).of_norm.hasSum.comp (tendsto_cutoff B)
  have he (N:ℕ) : FiniteSpectralCutoffTrace.cusp B N (Nat.cast_nonneg N) F G=
      ∑j∈B.cutoff N (Nat.cast_nonneg N),OriginalEvenBilinear.cuspProduct B F G j := by
    classical
    unfold FiniteSpectralCutoffTrace.cusp Basis.evenCutoff
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hp:B.parity j=1
    · simp [hp]
    · simp [OriginalEvenBilinear.cuspProduct,hp]
  simpa only [he,Function.comp_def] using ht

/-- The actual discarded even cusp products vanish for each fixed pair of vectors. -/
theorem tendsto_cuspError (B : Basis χ) (F G : DomainL2 q) :
    Tendsto (fun N : ℕ => FiniteSpectralCutoffTrace.cuspError B N (Nat.cast_nonneg N) F G)
      atTop (𝓝 0) := by
  simpa only [FiniteSpectralCutoffTrace.cuspError,sub_self] using
    (tendsto_cusp B F G).const_sub (∑'j,OriginalEvenBilinear.cuspProduct B F G j)

/-- The symmetric real intervals exhaust the selected spectral integral. -/
theorem tendsto_continuous (hχ : χ^2≠1) (F G : DomainL2 q) :
    Tendsto (fun N : ℕ => FiniteSpectralCutoffTrace.continuous χ hχ (-N) N F G) atTop
      (𝓝 ((2*Real.pi)⁻¹ • (∫t:ℝ,FiniteSpectralCutoffTrace.density χ hχ F G t))) := by
  have hu : (⋃N:ℕ,Icc (-(N:ℝ)) (N:ℝ))=univ := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_univ,iff_true]
    obtain ⟨N,hN⟩ := exists_nat_ge |x|
    exact ⟨N,by linarith [neg_abs_le x],(le_abs_self x).trans hN⟩
  have hm : Monotone (fun N:ℕ => Icc (-(N:ℝ)) (N:ℝ)) := by
    intro N M hNM x hx
    have h : (N:ℝ)≤M := by exact_mod_cast hNM
    exact ⟨by linarith [hx.1],hx.2.trans h⟩
  have ht := tendsto_setIntegral_of_monotone (fun N:ℕ => measurableSet_Icc) hm
    (FiniteSpectralCutoffTrace.integrable_density χ hχ F G).integrableOn
  simpa only [FiniteSpectralCutoffTrace.continuous,hu,setIntegral_univ] using
    ht.const_smul ((2*Real.pi)⁻¹)

/-- No selected continuous-spectrum error remains at a fixed pair after interval exhaustion. -/
theorem tendsto_continuousError (hχ : χ^2≠1) (F G : DomainL2 q) :
    Tendsto (fun N : ℕ => FiniteSpectralCutoffTrace.continuousError χ hχ (-N) N F G)
      atTop (𝓝 0) := by
  simpa only [FiniteSpectralCutoffTrace.continuousError,sub_self] using
    (tendsto_continuous hχ F G).const_sub ((2*Real.pi)⁻¹ • (∫t:ℝ,FiniteSpectralCutoffTrace.density χ hχ F G t))

/-- For any fixed finite arithmetic sum, both true localization errors tend to zero.
This does not interchange an infinite arithmetic sum with spectral truncation. -/
theorem tendsto_finite_errors (B : Basis χ) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (c : κ→ℂ) (F G : κ→DomainL2 q) :
    Tendsto (fun N:ℕ => ∑p∈s,c p*(FiniteSpectralCutoffTrace.cuspError B N
      (Nat.cast_nonneg N) (F p) (G p)+FiniteSpectralCutoffTrace.continuousError χ hχ
        (-N) N (F p) (G p))) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum s (fun p hp =>
    ((tendsto_cuspError B (F p) (G p)).add (tendsto_continuousError hχ (F p) (G p))).const_mul (c p))

end DirichletWeylBound.FiniteSpectralCutoffLimit
