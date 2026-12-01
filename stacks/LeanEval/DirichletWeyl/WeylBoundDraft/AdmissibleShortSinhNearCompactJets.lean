module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearCompactJets
open Complex Real Set MeasureTheory ProductMellin
open scoped ContDiff
open AdmissibleShortSinhNearCompactProfile

lemma smooth_exp : ContDiff ℝ ∞ (fun z : Space 4=>(Real.exp (z 3):ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (ProductMellin.contDiff_coordinate 3))

/-- Pointwise bounds for the genuine partial logarithmic jets of the original compact
integrand, uniform in every broad/dyadic window and in the two spatial integration variables. -/
theorem exists_integrand_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ) (m : Fin 3→ℝ)
      (a : BroadUniformLogProfile.Index),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → 0<R → R≤T → T/(64*Real.pi)≤X → 0<L →
      ∀j≤N,∀z : Space 4,∀v∈integrationBox,
      ‖iteratedFDeriv ℝ j (fun z=>integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v)) z‖≤
        C*(1+SinhNearPhaseCoefficients.scale R c m)^j := by
  have hK : IsCompact BroadLogCutoffFamily.box := ProductMellin.isCompact_box _ _
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhNearLogKernel.exists_bound hK N
  obtain ⟨W,hW,hw⟩ := SinhNearLowWindow.exists_bound N
  obtain ⟨E,hE,he⟩ := CompactJetBounds.exists_jet_bound smooth_exp hK N
  let G : ℝ := 2^N*W*E
  refine ⟨2^N*G*A,by dsimp [G];positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hs hX hR hRT hTX hL j hj z v hv
  let S := 1+SinhNearPhaseCoefficients.scale R c m
  have hS : 1≤S := by dsimp [S];linarith [SinhNearPhaseCoefficients.scale_pos hR c m]
  have hG : 0≤G := by dsimp [G];positivity
  have hf := smooth_integrand χ hΔ hDT hY₁ hY₂ s X R c L m a
  have hsupport : Function.support (fun z=>integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v))⊆BroadLogCutoffFamily.box := by
    intro z hz
    by_contra hn
    exact hz (zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hn h.1))
  apply CompactJetBounds.jet_bound_global hK.isClosed hsupport (by positivity : 0≤(2:ℝ)^N*G*A*S^j) j _ j le_rfl z
  intro i hi y hy
  have hshape := (SinhNearLowWindow.smooth a L m).mul smooth_exp
  have hshapeB (k : ℕ) (hk : k ≤ i) :
      ‖iteratedFDeriv ℝ k (fun z=>SinhNearLowWindow.value a L m z*(Real.exp (z 3):ℂ)) y‖≤G*S^k := by
    have hh := FourierProfileCalculus.mul_jet_bound (SinhNearLowWindow.smooth a L m) smooth_exp
      hW.le (by linarith : 0≤E) (by norm_num : (0:ℝ)≤1) k y
      (fun n hn=>by simpa only [one_pow,mul_one] using hw a L hL m n (hn.trans (hk.trans (hi.trans hj))) y)
      (fun n hn=>by simpa only [one_pow,mul_one] using he n (hn.trans (hk.trans (hi.trans hj))) y hy)
    simp only [one_pow,mul_one] at hh
    apply hh.trans
    calc
      _ ≤ G := by dsimp [G];gcongr <;> first | omega | norm_num
      _ ≤ G*S^k := le_mul_of_one_le_right hG (one_le_pow₀ hS)
  have hkchart := (AdmissibleShortSinhNearLogKernel.smooth χ hΔ hDT hY₁ hY₂ s X R c m).comp
    (contDiff_id.prodMk (contDiff_const (c:=v.2)))
  have hk : ContDiff ℝ ∞ (fun z : Space 4=>AdmissibleShortSinhNearLogKernel.kernel χ T Δ Y₁ Y₂ s X R c m ((z,v.1),v.2)) :=
    hkchart.comp (contDiff_id.prodMk contDiff_const)
  have hkB (k : ℕ) (hk : k ≤ i) :
      ‖iteratedFDeriv ℝ k (fun z=>AdmissibleShortSinhNearLogKernel.kernel χ T Δ Y₁ Y₂ s X R c m ((z,v.1),v.2)) y‖≤A*S^k :=
    (PartialJetNorm.norm_slice_le hkchart k y v.1).trans
      (ha χ T Δ Y₁ Y₂ s X R c m hΔ hDT hY₁ hY₂ hs hX hR hRT hTX k (hk.trans (hi.trans hj)) (y,v.1) ⟨hy,hv.1⟩ v.2)
  have hh := FourierProfileCalculus.mul_jet_bound hshape hk hG hA.le (by linarith : 0≤S) i y hshapeB hkB
  have heq : (fun z=>integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v))=
      (fun z=>ShortSmallCutoff.cutoff v.1 •
        ((SinhNearLowWindow.value a L m z*(Real.exp (z 3):ℂ))*
          AdmissibleShortSinhNearLogKernel.kernel χ T Δ Y₁ Y₂ s X R c m ((z,v.1),v.2))) := by
    funext z
    unfold integrand
    simp only [smul_eq_mul]
    ring
  rw [heq,iteratedFDeriv_const_smul_apply' ((hshape.mul hk).contDiffAt.of_le (by simp)),norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (ShortSmallCutoff.norm_le_one _)).trans
  apply hh.trans
  gcongr <;> first | omega | norm_num

/-- Full true logarithmic jets of the actual compact near profile, after both spatial
and nearzero integrations, with uniform polynomial dependence on the original coefficients. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ) (m : Fin 3→ℝ)
      (a : BroadUniformLogProfile.Index),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → 0<R → R≤T → T/(64*Real.pi)≤X → 0<L →
      ∀z : Space 4,‖iteratedFDeriv ℝ N (profile χ T Δ Y₁ Y₂ s X R c L m a) z‖≤
        C*(1+SinhNearPhaseCoefficients.scale R c m)^N := by
  obtain ⟨A,hA,ha⟩ := exists_integrand_bound N
  refine ⟨((volume integrationBox).toReal+1)*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hs hX hR hRT hTX hL z
  let B : ℝ := A*(1+SinhNearPhaseCoefficients.scale R c m)^N
  have hB : 0≤B := by dsimp [B];have := SinhNearPhaseCoefficients.scale_pos hR c m;positivity
  have hmajor : Integrable (integrationBox.indicator (fun _ : Integration=>B)) :=
    (integrableOn_const compact_integrationBox.measure_lt_top.ne).integrable_indicator compact_integrationBox.measurableSet
  have hf := smooth_integrand χ hΔ hDT hY₁ hY₂ s X R c L m a
  have hh := CompactIntegralJet.norm_le volume hf (ProductMellin.isCompact_box _ _) compact_integrationBox
    (zero_outside χ T Δ Y₁ Y₂ s X R c L m a) N z hmajor (fun v=>by
      by_cases hv : v∈integrationBox
      · rw [Set.indicator_of_mem hv]
        exact ha χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hs hX hR hRT hTX hL N le_rfl z v hv
      · rw [Set.indicator_of_notMem hv]
        have he : (fun z=>integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v))=0 :=
          funext (fun z=>zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hv h.2))
        simp only [he,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,le_refl])
  apply hh.trans
  rw [integral_indicator compact_integrationBox.measurableSet,setIntegral_const,smul_eq_mul]
  change (volume integrationBox).toReal*B≤_
  dsimp [B]
  nlinarith
end DirichletWeylBound.AdmissibleShortSinhNearCompactJets
