module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalErrorNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellFixedPrincipalError

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhContourError
open Complex Real Set ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart AdmissibleShortSinhPrincipalTerms

/-- The literal normalized original contour error, with a quantitative alternative:
its original support forces R<=G Tr, or the actual contour is zero. -/
theorem exists_bound (Kcut : ℝ)(hKcut : 1≤Kcut)(c ε : ℝ)(hc : 0<c)(hc2 : c<1/2)
    (hε : 0<ε)(hε1 : ε≤1) : ∃K G R₀ : ℝ,1≤K ∧ 0<G ∧ 4≤R₀ ∧
    ∀W : ℝ,0≤W → ∀N A : ℕ,∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ b r R : ℝ,∀M : ℕ,
    ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : PhysicalProfileDyadic.Index 4,
    64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      contour χ T Δ R r Kcut M v e k σ b c (T*r/(2*K)) (W*(T*r))‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^20/(T*r)^A ∧
    (R≤G*(T*r) ∨ contour χ T Δ R r Kcut M v e k σ b c (T*r/(2*K)) (W*(T*r))=0) := by
  obtain ⟨K,hK,hraw⟩ := SinhShellFixedPrincipalError.exists_bound BroadUniformLogProfile.family Kcut hKcut c ε hc hc2 hε
  obtain ⟨D,hD,hsupport⟩ := AdmissibleShortSinhPrincipalSupport.exists_bounds
  obtain ⟨J,hJ,hnorm⟩ := SinhPrincipalErrorNormalization.exists_bound
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨K,32*D,8192*D+64*D*K,hK,by positivity,by nlinarith only [hD,mul_pos hD0 hK0],?_⟩
  intro W hW N A
  obtain ⟨C,hC,hraw⟩ := hraw W hW N A 0 0 0
  refine ⟨C*J,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ b r R M v e k hT hσ hΔ hDT hbt hr hr1 hR hv hXlo hXhi
  have hR4 : 4≤R := by nlinarith only [hR,hD,mul_pos hD0 hK0]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  by_cases ha : AdmissibleShortSinhPrincipalSupport.active q v e k σ r R
  · obtain ⟨hTr,hU,hRad,ha⟩ := hsupport q T σ r R K v e k hK hr hR hXhi ha
    refine ⟨?_,Or.inl hRad⟩
    have hb := hraw q hq χ hχ (AdmissibleShortHFullFamily.cutoffs q T M,k) σ (-1) T Δ b
      (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
      (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
      (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)
      (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)
      hσ (by norm_num) hΔ hDT hbt hr hr1 hR4 hTr hU
      (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) (r^2)
    have hn := hnorm q χ T Δ σ r (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2) c ε
      v e k N A hT (by linarith only [hΔ]) hσ hr hr1 hU hc.le hc2.le hε.le hε1 hv ha hXlo
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    convert mul_le_mul_of_nonneg_left hn hC.le using 1 <;> ring
  · have hz := AdmissibleShortSinhPrincipalSupport.coefficient_zero χ T Δ b Kcut (R:=R) hr hr1
      (by linarith only [hR4]) M v e k σ ha
    have he : contour χ T Δ R r Kcut M v e k σ b c (T*r/(2*K)) (W*(T*r))=0 := by
      rw [contour,amplitude,hz,PhysicalPrincipalZero.amplitude,PhysicalPrincipalZero.remainder]
    refine ⟨?_,Or.inr he⟩
    rw [he,mul_zero,norm_zero]
    positivity

end DirichletWeylBound.AdmissibleShortSinhContourError
