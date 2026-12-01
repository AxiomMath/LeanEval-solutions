module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicNonprincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallHalfNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallNonprincipal
open Complex Real Set MeasureTheory PhysicalProfileDyadic ProductMellin HOctantPoisson

/-- Literal actual nonprincipal part at an honest half-contour. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) (σ a : ℝ) : ℂ :=
  AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q false e)
    (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      AdmissibleShortRetainedHCompact.cutoff) (fun _=>1/2+a)) (fun _=>1/2+a)

/-- The decomposition is of the unchanged full compact packet; the nonprincipal contour shift
is justified by smoothness and the actual physical support. -/
lemma series_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T Δ σ c a : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hσ : σ^2=1) (hc : 0<c) (ha : 0<a)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff=
      SelectedSmallPrincipal.term χ T Δ M v e k σ c+term χ T Δ M v e k σ a := by
  rw [AdmissibleShortRetainedHSpectrum.series_eq_both_errors hq χ hχ hΔ hDT hσ M v e k
    AdmissibleShortRetainedHCompact.smooth AdmissibleShortRetainedHCompact.compact (fun _=>1+c) (fun _=>by linarith)]
  unfold SelectedSmallPrincipal.term term AnisotropicProfileError.error
  rw [ProductMellinShift.nonprincipal_integral_eq hq χ hχ _
    (AdmissibleShortRetainedHSmooth.smooth χ hΔ hDT hσ M v e k
      AdmissibleShortRetainedHCompact.smooth AdmissibleShortRetainedHCompact.compact)
    (fun _=>by norm_num) (AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ _) _
    (fun _=>1/2+a) (fun _=>by linarith) (fun _=>by linarith)]

lemma loss_le {U Q θ : ℝ} (hU : 0≤U) (hQ : 1≤Q) (hθ : 0≤θ) (hb : U≤Q^θ) :
    (1+U)^11≤2^11*Q^(11*θ) := by
  have hpow : 1≤Q^θ := Real.one_le_rpow hQ hθ
  calc
    _ ≤ (2*Q^θ)^11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    _ = _ := by
      rw [mul_pow,←Real.rpow_natCast (Q^θ) 11,←Real.rpow_mul (by linarith : 0≤Q)]
      congr 2
      norm_num
      ring

/-- Exact outer coefficient and small-U loss for the genuine nonprincipal part.
Only the coarse good(Q) index set is needed for this part. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → 0≤θ →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    k∈AdmissibleShortActualBranchDecomposition.small q T θ K v e σ →
    ‖term χ T Δ M v e k σ a‖≤C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*((q:ℝ)*T)^(21*a+11*θ) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortParabolicNonprincipal.exists_bound hA hprime ha ha1
  obtain ⟨D,hD,hd⟩ := SelectedSmallHalfNormalization.exists_bound a ha.le
  refine ⟨2^11*C*D,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hθ hv hk
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hk' := (Finset.mem_filter.mp hk).1
  have hX := AdmissibleShortHGaussianNormalized.center_pos q v.2 (scales k) (scales_pos k)
  have hU : T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k)≤((q:ℝ)*T)^θ :=
    (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
  have hl := loss_le (by positivity : 0≤T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k)) hQ hθ hU
  have hn := hd q χ T Δ σ K v e k hT (by linarith) hσ hv hk'
  apply (hb q hq χ hχ T Δ σ M K v e k hT hΔ hDT hσ hk').trans
  calc
    _ = C*(Δ^22*(∏i,scales k i^(1/2+a))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
      (AdmissibleShortHGaussianNormalized.center q v.2 (scales k))^(-3/2:ℝ)/T*(q:ℝ)^(3/2+a))*
      (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k))^11 := by ring
    _ ≤ C*(D*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^23*((q:ℝ)*T)^(21*a))*
      (2^11*((q:ℝ)*T)^(11*θ)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hn hC.le) hl (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hQ0];ring

end DirichletWeylBound.SelectedSmallNonprincipal
