module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadPhysicalMassBound
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortBroadPhysicalMass

/-- Literal broad finite H-family sum with its original coefficient and selected physical partition. -/
def family (q : ℕ)(T : ℝ)(M : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4))
    (f : DyadicTailSummation.Index→Signs→GlobalHSeries.Index→ℂ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,AdmissibleShortHFullFamily.coefficient q v*
    ∑z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),(mass (AdmissibleShortHFullFamily.cutoffs q T M) (S v) z:ℂ)*f v e z

def loss (M : ℕ) : ℝ := AdmissibleShortSmallXCount.exponent M+6

lemma loss_nonneg (M : ℕ) : 0≤loss M := by unfold loss;linarith [AdmissibleShortSmallXCount.exponent_nonneg M]

lemma original_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4)) :
    (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
      ∑k∈S v,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k)=
    family q T M S (fun v e z=>AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
      (octant e (HActualMellin.frequency z))) := by
  simp_rw [sum_series_eq χ hχ]
  rfl

lemma family_add (q : ℕ)(T : ℝ)(M : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4))
    (f g : DyadicTailSummation.Index→Signs→GlobalHSeries.Index→ℂ) :
    family q T M S (fun v e z=>f v e z+g v e z)=family q T M S f+family q T M S g := by
  simp only [family,mul_add,Finset.sum_add_distrib]

/-- A single harmonic original d-weight estimate handles every selected subfamily.
No packet-count factor occurs; only the true broad finite cutoff and spatial volume costs remain. -/
theorem exists_bound : ∃D : ℝ,0<D ∧
    ∀(q : ℕ)[NeZero q](T : ℝ)(M K : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4))
      (f : DyadicTailSummation.Index→Signs→GlobalHSeries.Index→ℂ)(E : ℝ),
      2≤(q:ℝ)*T → 0≤E → (∀v,S v⊆packets 4 K) →
      (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
      (∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀e z,
        z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)) → mass (AdmissibleShortHFullFamily.cutoffs q T M) (S v) z≠0 →
        ‖f v e z‖≤E*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)) →
      ‖family q T M S f‖≤D*E*((q:ℝ)*T)^loss M := by
  obtain ⟨D,hD,hd⟩ := AdmissibleShortOuterMass.exists_weighted_bound 1 (by norm_num)
  refine ⟨2048*D,by positivity,?_⟩
  intro q iq T M K S f E hQ hE hS hK hf
  have hQ0 : 0<(q:ℝ)*T := by linarith
  let N : ℝ := ((PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M))).card:ℝ)
  have hN : 0≤N := Nat.cast_nonneg _
  have hNb : N≤256*((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M := AdmissibleShortBroadPhysicalCount.cutoff_card_bound hQ M
  have hsum : (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖)≤D*((q:ℝ)*T) := by
    simpa using hd q ((q:ℝ)*T) hQ
  have hb (v : DyadicTailSummation.Index)(hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))(e : Signs) :
      ‖AdmissibleShortHFullFamily.coefficient q v*
        ∑z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),(mass (AdmissibleShortHFullFamily.cutoffs q T M) (S v) z:ℂ)*f v e z‖≤
      ‖AdmissibleShortHFullFamily.coefficient q v‖*N*(E*((q:ℝ)*T)^5) := by
    rw [norm_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑_z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),E*((q:ℝ)*T)^5 := by
        apply Finset.sum_le_sum
        intro z hz
        by_cases hm : mass (AdmissibleShortHFullFamily.cutoffs q T M) (S v) z=0
        · simp only [hm,Complex.ofReal_zero,zero_mul,norm_zero];positivity
        · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg _ _ _)]
          apply (mul_le_of_le_one_left (norm_nonneg _) (le_one K (hS v) hK hz)).trans
          exact (hf v hv e z hz hm).trans (mul_le_mul_of_nonneg_left (AdmissibleShortSmallXCount.volume_bound hQ hv) hE)
      _ = _ := by simp [N]
  calc
    ‖family q T M S f‖≤∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
      ‖AdmissibleShortHFullFamily.coefficient q v*
        ∑z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),(mass (AdmissibleShortHFullFamily.cutoffs q T M) (S v) z:ℂ)*f v e z‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>norm_sum_le _ _))
    _ ≤ ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑_e : Signs,
      ‖AdmissibleShortHFullFamily.coefficient q v‖*N*(E*((q:ℝ)*T)^5) :=
      Finset.sum_le_sum (fun v hv=>Finset.sum_le_sum (fun e _=>hb v hv e))
    _ = (8*E)*N*((q:ℝ)*T)^5*(∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      norm_num
      ring
    _ ≤ (8*E)*(256*((q:ℝ)*T)^AdmissibleShortSmallXCount.exponent M)*((q:ℝ)*T)^5*(D*((q:ℝ)*T)) := by gcongr
    _ = _ := by
      unfold loss
      rw [Real.rpow_add hQ0,Real.rpow_ofNat]
      ring

end DirichletWeylBound.AdmissibleShortBroadPhysicalMassBound
