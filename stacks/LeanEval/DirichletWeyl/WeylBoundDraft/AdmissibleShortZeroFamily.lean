module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroFamily
open Real HOctantPoisson DyadicTailSummation AdmissibleShortDyadicWindow
open DyadicPoisson
open scoped FourierTransform

/-- The actual retained outer family, restricted only to explicitly selected modulus sets. -/
def family {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (s : Index → Finset ℕ+) (S : Finset Frequency) : ℂ :=
  ∑v∈good ((q:ℝ)*T),AdmissibleShortHFullFamily.coefficient q v*
    AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S

/-- Full d and dyadic summation preserves the Delta*T arithmetic scale, up to explicit
arbitrarily small powers. The only transform premise is the actual zero-frequency estimate. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (b : Bool) (T Δ B D : ℝ),
      2≤(q:ℝ)*T → 1≤T → 1≤D → 0≤Δ → 0≤B →
      ∀ (s : Index → Finset ℕ+) (S : Finset Frequency) (C : Index → ℝ) (R : Index → ℕ → ℝ),
      (∀v∈good ((q:ℝ)*T),(q:ℝ)/2≤C v) →
      (∀v∈good ((q:ℝ)*T),scales v.2 1*scales v.2 2≤(q:ℝ)^2*T^2*D^2) →
      (∀v∈good ((q:ℝ)*T),T≤sqrt (scales v.2 0*scales v.2 1*scales v.2 2)/C v ∧
        sqrt (scales v.2 0*scales v.2 1*scales v.2 2)/C v≤T*D) →
      (∀v∈good ((q:ℝ)*T),∀r∈s v,C v/2≤(q:ℝ)*r.val ∧ (q:ℝ)*r.val≤2*C v) →
      (∀v∈good ((q:ℝ)*T),∀r∈s v,0<R v r.val ∧ R v r.val≤D) →
      (∀v∈good ((q:ℝ)*T),∀r∈s v,∀m : ZeroFrequencyDecay.Frequency,m.1*m.2.1*m.2.2=0 →
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ ((v.1+1:ℕ):ℝ) ((q*r.val:ℕ):ℝ) v.2 b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖≤
          (B*Δ*sqrt (scales v.2 0*scales v.2 1*scales v.2 2))*ZeroFrequencyDecay.decayProduct
            (scales v.2 0/((q:ℝ)*r.val*R v r.val)) (scales v.2 1/((q:ℝ)*r.val*R v r.val))
            (scales v.2 2/((q:ℝ)*r.val*R v r.val)) m) →
      ‖family χ b T Δ s S‖≤K*B*(q:ℝ)^ε*((q:ℝ)*T)^ε*Δ*T*D^4*(q.divisors.card:ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := AdmissibleShortZeroBound.exists_shell_bound ε hε
  obtain ⟨J,hJ,hm⟩ := AdmissibleShortOuterMass.exists_weighted_bound ε hε
  refine ⟨K*J,by positivity,?_⟩
  intro q _ hq χ hχ b T Δ B D hQT hT hD hΔ hB s S C R hC hpair hX hs hR hF
  let W : ℝ := K*B*(q:ℝ)^ε*Δ*T*D^4*(q.divisors.card:ℝ)^2
  have hW : 0≤W := by dsimp [W];positivity
  have hp (v : Index) (hv : v∈good ((q:ℝ)*T)) :
      ‖AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S‖≤W :=
    hb q hq χ hχ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S (scales v.2) (R v) B (C v) D
      (fun i=>one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (hC v hv) hT hD hΔ hB (hpair v hv)
      (hX v hv).1 (hX v hv).2 (hs v hv) (hR v hv) (hF v hv)
  calc
    _ ≤ ∑v∈good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v*
        AdmissibleShortZeroFinite.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2 (s v) S‖ := norm_sum_le _ _
    _ ≤ ∑v∈good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖*W := by
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hp v hv) (norm_nonneg _)
    _ = (∑v∈good ((q:ℝ)*T),‖AdmissibleShortHFullFamily.coefficient q v‖)*W := by rw [Finset.sum_mul]
    _ ≤ (J*((q:ℝ)*T)^ε)*W := mul_le_mul_of_nonneg_right (hm q ((q:ℝ)*T) hQT) hW
    _ = _ := by dsimp [W];ring

/-- Actual modulus-complement remainder, retaining every frequency and outer coefficient. -/
def outside {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ)
    (M : ℕ) (s : Index → Finset ℕ+) : ℂ :=
  family χ b T Δ (fun v=>PositiveFourReindex.initial (AdmissibleShortHFullFamily.modulusCutoff q T M)\s v)
    (FrequencyLatticeTail.box (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ))

/-- The original retained zero residual splits exactly into selected shells and the explicit
complement. No zero mode or off-shell transformed term is discarded. -/
theorem actual_decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (b : Bool) (T Δ : ℝ) (M : ℕ) (s : Index → Finset ℕ+)
    (hs : ∀v∈good ((q:ℝ)*T),s v⊆PositiveFourReindex.initial (AdmissibleShortHFullFamily.modulusCutoff q T M)) :
    AdmissibleShortHFullFamily.zeroResidual χ b T Δ M=
      family χ b T Δ s (FrequencyLatticeTail.box (AdmissibleShortHFullFamily.frequencyCutoff q T M:ℝ))+
      outside χ b T Δ M s := by
  classical
  unfold AdmissibleShortHFullFamily.zeroResidual outside family
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [←mul_add]
  congr 1
  rw [AdmissibleShortZeroFinite.actual_eq]
  unfold AdmissibleShortZeroFinite.finite
  symm
  rw [add_comm]
  exact Finset.sum_sdiff (hs v hv)

end DirichletWeylBound.AdmissibleShortZeroFamily
