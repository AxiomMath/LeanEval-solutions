module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalErrorNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellFixedPrincipalTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhTailError
open Complex Real Set ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart AdmissibleShortSinhPrincipalTerms

/-- The actual normalized omitted-y principal spectrum retains every physical
factor, with one tail threshold independent of all decay orders. -/
theorem exists_bound (Kcut : ℝ)(hKcut : 1≤Kcut)(c ε : ℝ)(hc : 0<c)(hc2 : c<1/2)
    (hε : 0<ε)(hε1 : ε≤1) : ∃W G R₀ : ℝ,1≤W ∧ 0<G ∧ 4≤R₀ ∧
    ∀N A : ℕ,∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ σ b r R B : ℝ,∀M : ℕ,
    ∀v : DyadicTailSummation.Index,∀e : Signs,∀k : PhysicalProfileDyadic.Index 4,
    64*Real.pi≤T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R → W≤B →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      tail χ T Δ R r Kcut M v e k σ b c (B*(T*r))‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^20/(T*r)^A ∧
    (R≤G*(T*r) ∨ tail χ T Δ R r Kcut M v e k σ b c (B*(T*r))=0) := by
  obtain ⟨W,hW,hraw⟩ := SinhShellFixedPrincipalTail.exists_bound BroadUniformLogProfile.family Kcut hKcut c ε hc hε
  obtain ⟨D,hD,hsupport⟩ := AdmissibleShortSinhPrincipalSupport.exists_bounds
  obtain ⟨J,hJ,hnorm⟩ := SinhPrincipalErrorNormalization.exists_bound
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  refine ⟨W,32*D,8256*D,hW,by positivity,by linarith only [hD],?_⟩
  intro N A
  obtain ⟨C,hC,hraw⟩ := hraw N A 0 0 0
  refine ⟨C*J,by positivity,?_⟩
  intro q _ hq χ hχ T Δ σ b r R B M v e k hT hσ hΔ hDT hbt hr hr1 hR hB hv hXlo hXhi
  have hR4 : 4≤R := by linarith only [hR,hD]
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  by_cases ha : AdmissibleShortSinhPrincipalSupport.active q v e k σ r R
  · obtain ⟨hTr,hU,hRad,ha⟩ := hsupport q T σ r R 1 v e k le_rfl hr (by linarith only [hR]) hXhi ha
    refine ⟨?_,Or.inl hRad⟩
    have hb := hraw q hq χ hχ (AdmissibleShortHFullFamily.cutoffs q T M,k) σ (-1) T Δ b
      (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
      (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
      (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)
      (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r)
      hσ (by norm_num) hΔ hDT hbt hr hr1 hR4 (by linarith only [hTr]) hU
      (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) (r^2) B hB
    have hn := hnorm q χ T Δ σ r (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2) c ε
      v e k N A hT (by linarith only [hΔ]) hσ hr hr1 hU hc.le hc2.le hε.le hε1 hv ha hXlo
    have hqp : (q:ℝ)^ε≤(q:ℝ)^(c+ε) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast NeZero.one_le) (by linarith only [hc])
    have hp := CompactMellinScaleEnvelope.product_le (PhysicalProfileDyadic.scales k)
      (PhysicalProfileDyadic.scales_pos k) (1-c) (1+c) (fun _=>1+c) (fun _=>⟨by linarith only [hc],le_rfl⟩)
    have hp0 : 0≤∏i,PhysicalProfileDyadic.scales k i^(1+c) :=
      Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
    have hb' : ‖tail χ T Δ R r Kcut M v e k σ b c (B*(T*r))‖≤
      C*(q:ℝ)^(c+ε)*CompactMellinScaleEnvelope.scale (PhysicalProfileDyadic.scales k) (1-c) (1+c)*r*
      (Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)))^(-3/2:ℝ)/
      (1+Δ*r/2)^N/Real.sqrt (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)/(T*r)^A := by
      apply hb.trans
      calc
        _ = (C*r*(Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)))^(-3/2:ℝ)/
          (1+Δ*r/2)^N/Real.sqrt (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)/(T*r)^A)*
          ((q:ℝ)^ε*(∏i,PhysicalProfileDyadic.scales k i^(1+c))) := by ring
        _ ≤ (C*r*(Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)))^(-3/2:ℝ)/
          (1+Δ*r/2)^N/Real.sqrt (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2)/(T*r)^A)*
          ((q:ℝ)^(c+ε)*CompactMellinScaleEnvelope.scale (PhysicalProfileDyadic.scales k) (1-c) (1+c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hqp hp hp0 (by positivity)) (by positivity)
        _ = _ := by ring
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans
    convert mul_le_mul_of_nonneg_left hn hC.le using 1 <;> ring
  · have hz := AdmissibleShortSinhPrincipalSupport.coefficient_zero χ T Δ b Kcut (R:=R) hr hr1
      (by linarith only [hR4]) M v e k σ ha
    have he : tail χ T Δ R r Kcut M v e k σ b c (B*(T*r))=0 := by
      rw [tail,hz,PhysicalPrincipalZero.tail]
    refine ⟨?_,Or.inr he⟩
    rw [he,mul_zero,norm_zero]
    positivity

end DirichletWeylBound.AdmissibleShortSinhTailError
