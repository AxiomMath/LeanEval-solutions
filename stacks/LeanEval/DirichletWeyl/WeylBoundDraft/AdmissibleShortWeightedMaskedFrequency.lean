module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMaskedFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortWeightedFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortWeightedMaskedFrequency
open Complex Real AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli AdmissibleShortFiniteBlocks

/-- The genuine original weighted block with a frequency mask, before any character projection. -/
def block {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T Δ : ℝ)(b : Bool)(v : DyadicTailSummation.Index)(ω : (Fin 3→ℤ)→ℂ) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*∑'m,ω m*AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m

lemma coefficient_norm_le (q : ℕ) (v : DyadicTailSummation.Index) :
    ‖AdmissibleShortHFullFamily.coefficient q v‖≤2 := by
  unfold AdmissibleShortHFullFamily.coefficient
  split_ifs
  · rw [AdmissibleShortAssemblyTail.coefficient_eq,Complex.norm_of_nonneg (by positivity)]
    have hd : ((v.1+1:ℕ):ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v.1))
    linarith
  · simp

/-- A bounded mask supported outside the original frequency cube has the same absolute saving
through all retained dyadic blocks and the chosen enlarged modulus range. -/
theorem exists_bound (B L : ℝ)(hL : 0≤L)(N : ℕ)
    (hN : 90*(max L 3)+15+(B+L+12)≤2*(N:ℝ)) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀(b : Bool)(ω : ℕ→DyadicTailSummation.Index→(Fin 3→ℤ)→ℂ),
      (∀r v m,‖ω r v m‖≤1) →
      (∀r v,∀m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(N:ℝ)),ω r v m=0) →
      ‖∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v (ω r v)‖≤
        C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortMaskedFrequency.exists_bound (max L 3) (B+L+12)
    (le_trans hL (le_max_left ..)) N hN
  refine ⟨32*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b ω hω hzero
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hT : 1≤T := by nlinarith
  have hp (r : ℕ)(hr : r∈moduli q ((q:ℝ)*T) L)(v : DyadicTailSummation.Index)(hv : v∈good ((q:ℝ)*T)) :
      ‖block (r:=r+1) χ T Δ b v (ω r v)‖≤2*C*((q:ℝ)*T)^(-(B+L+12)) := by
    have hc : ((q*(r+1):ℕ):ℝ)≤((q:ℝ)*T)^(max L 3) :=
      ((mem_moduli (NeZero.one_le : 1≤q) hQ0.le).mp hr).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..))
    have hh := hb q (r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 hT hΔ hDT (by positivity) hc (scales_bound hQ hv) b
      (ω r v) (hω r v) (hzero r v)
    have hsum : ‖∑'m,ω r v m*AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m‖≤
        C*((q:ℝ)*T)^(-(B+L+12)) := by
      apply (norm_tsum_le_tsum_norm ?_).trans hh
      apply ((AdmissibleShortDyadicPoisson.absolute_summability (r:=r+1) χ T (Δ:=Δ) (d:=((v.1+1:ℕ):ℝ)) (by linarith) (by positivity) v.2 b).2).of_nonneg_of_le (fun _=>norm_nonneg _)
      intro m
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω r v m)
    rw [block,norm_mul]
    calc
      _ ≤ 2*(C*((q:ℝ)*T)^(-(B+L+12))) := mul_le_mul (coefficient_norm_le q v) hsum (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),2*C*((q:ℝ)*T)^(-(B+L+12)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv=>hp r hr v hv))))
    _ = (moduli q ((q:ℝ)*T) L).card*((good ((q:ℝ)*T)).card*(2*C*((q:ℝ)*T)^(-(B+L+12)))) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((q:ℝ)*T)^L*(16*((q:ℝ)*T)^12*(2*C*((q:ℝ)*T)^(-(B+L+12)))) := by
      gcongr
      · exact DyadicTailModuli.card_le q hQ0.le
      · exact AdmissibleShortDyadicWindow.card_le hQ
    _ = _ := by
      rw [←Real.rpow_natCast ((q:ℝ)*T) 12]
      have he : ((q:ℝ)*T)^L*((q:ℝ)*T)^(12:ℝ)*((q:ℝ)*T)^(-(B+L+12))=((q:ℝ)*T)^(-B) := by
        rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
        congr 1
        ring
      calc
        _ = 32*C*(((q:ℝ)*T)^L*((q:ℝ)*T)^(12:ℝ)*((q:ℝ)*T)^(-(B+L+12))) := by ring_nf
        _ = _ := by rw [he]
end DirichletWeylBound.AdmissibleShortWeightedMaskedFrequency
