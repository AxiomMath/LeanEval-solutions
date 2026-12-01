module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadPhysicalPacketCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhBroadPacketCount
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortHFullFamily

def order (M : ℕ) : ℝ := (AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ)+
  AdmissibleShortFiniteRestriction.modulusOrder M

lemma order_nonneg (M : ℕ) : 0≤order M := by
  unfold order AdmissibleShortFiniteRestriction.modulusOrder
  positivity

lemma cutoff_le {q : ℕ}[NeZero q]{T : ℝ}(hQ : 1≤(q:ℝ)*T)(M : ℕ)(i : Fin 4) :
    (cutoffs q T M i:ℝ)≤((q:ℝ)*T)^order M := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hfreq : (frequencyCutoff q T M:ℝ)≤((q:ℝ)*T)^order M := by
    apply (Nat.floor_le (by positivity)).trans
    apply Real.rpow_le_rpow_of_exponent_le hQ
    have hm : 0≤AdmissibleShortFiniteRestriction.modulusOrder M := by
      unfold AdmissibleShortFiniteRestriction.modulusOrder
      positivity
    unfold order
    linarith only [hm]
  have hmod : (modulusCutoff q T M:ℝ)≤((q:ℝ)*T)^order M := by
    apply (Nat.floor_le (by positivity)).trans
    apply (div_le_self (by positivity) hq).trans
    apply Real.rpow_le_rpow_of_exponent_le hQ
    unfold order
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  fin_cases i
  · exact hfreq
  · exact hfreq
  · exact hfreq
  · exact hmod

/-- Original broad physical dyadic packets cost arbitrarily small powers, uniformly arbitrary K. -/
theorem exists_bound (ε : ℝ)(hε : 0<ε)(M : ℕ) : ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](T : ℝ)(K : ℕ),
    2≤(q:ℝ)*T →
      ((BroadPhysicalPacketCount.relevant (cutoffs q T M) K).card:ℝ)≤C*((q:ℝ)*T)^ε := by
  obtain ⟨C,hC,hb⟩ := DyadicScaleCount.exists_card_bound 4 (L:=order M+4) (by linarith [order_nonneg M]) hε
  refine ⟨C,hC,?_⟩
  intro q _ T K hQ
  have hQ1 : 1≤(q:ℝ)*T := by linarith only [hQ]
  have hQ0 : 0<(q:ℝ)*T := by linarith only [hQ]
  apply hb _ hQ1
  intro k hk i
  obtain ⟨_,x,hx⟩ := BroadPhysicalPacketCount.mem_relevant.mp hk
  have hs := BroadPhysicalPacketCount.scale_upper hx i
  have hp : 1≤((q:ℝ)*T)^order M := Real.one_le_rpow hQ1 (order_nonneg M)
  have h16 : (16:ℝ)≤((q:ℝ)*T)^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hQ 4]
  calc
    (2:ℝ)^(k i)=2*scales k i := by unfold scales;ring
    _ ≤ 8*((cutoffs q T M i:ℝ)+1) := by linarith only [hs]
    _ ≤ 16*((q:ℝ)*T)^order M := by nlinarith only [cutoff_le hQ1 M i,hp]
    _ ≤ ((q:ℝ)*T)^4*((q:ℝ)*T)^order M := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = _ := by rw [Real.rpow_add hQ0,Real.rpow_ofNat];ring

end DirichletWeylBound.SinhBroadPacketCount
