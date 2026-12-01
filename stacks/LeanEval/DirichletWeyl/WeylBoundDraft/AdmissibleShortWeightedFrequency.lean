module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFiniteBlocks
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFrequencyOrderBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFiniteRestriction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortWeightedFrequency
open Complex Real AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli AdmissibleShortFiniteBlocks

/-- Full-frequency restoration for arbitrary bounded modulus weights at the original finite
spatial window, with an explicit sufficient cutoff order. -/
theorem exists_error (B L : ℝ)(hL : 0≤L)(N : ℕ)
    (hN : 90*(max L 3)+15+(B+L+12)≤2*(N:ℝ)) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀(b : Bool)(ω : ℕ→ℝ),(∀r,|ω r|≤1) →
      ‖(∑r∈moduli q ((q:ℝ)*T) L,(ω r:ℂ)*∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)-
        ∑r∈moduli q ((q:ℝ)*T) L,(ω r:ℂ)*∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ N b v‖≤
          C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFrequencyOrderBound.exists_error (max L 3) (B+L+12)
    (le_trans hL (le_max_left ..)) N hN
  refine ⟨32*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b ω hω
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hT : 1≤T := by nlinarith
  have hp (r : ℕ)(hr : r∈moduli q ((q:ℝ)*T) L)(v : DyadicTailSummation.Index)(hv : v∈good ((q:ℝ)*T)) :
      ‖block (r:=r+1) χ T Δ b v-finiteBlock (r:=r+1) χ T Δ N b v‖≤2*C*((q:ℝ)*T)^(-(B+L+12)) := by
    have hc : ((q*(r+1):ℕ):ℝ)≤((q:ℝ)*T)^(max L 3) :=
      ((mem_moduli (NeZero.one_le : 1≤q) hQ0.le).mp hr).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..))
    have hh := hb q (r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 hT hΔ hDT (by positivity) hc (scales_bound hQ hv) b
    unfold block finiteBlock
    split_ifs
    · rw [←mul_sub,norm_mul,AdmissibleShortAssemblyTail.coefficient_eq,Complex.norm_of_nonneg (by positivity)]
      have hd : ((v.1+1:ℕ):ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v.1))
      calc
        _ ≤ (2*((v.1+1:ℕ):ℝ)⁻¹)*(C*((q:ℝ)*T)^(-(B+L+12))) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ 2*(C*((q:ℝ)*T)^(-(B+L+12))) := by gcongr;linarith
        _ = _ := by ring
    · simp only [sub_self,norm_zero];positivity
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,‖(ω r:ℂ)*((∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)-
        ∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ N b v)‖ := norm_sum_le _ _
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),2*C*((q:ℝ)*T)^(-(B+L+12)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hω r)).trans
      rw [←Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv=>hp r hr v hv))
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

/-- Broadening the modulus support by Q² while keeping the ORIGINAL frequency cutoff
costs at most182 fixed conductor powers. -/
lemma broad_order (M : ℕ) :
    90*max (AdmissibleShortFiniteRestriction.modulusOrder M+2) 3+15+
      (((M:ℝ)-182)+(AdmissibleShortFiniteRestriction.modulusOrder M+2)+12)≤
        2*(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ) := by
  have hL : 3≤AdmissibleShortFiniteRestriction.modulusOrder M := by
    unfold AdmissibleShortFiniteRestriction.modulusOrder ShortModulusScalar.cutoffExponent
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hM : (0:ℝ)≤M := Nat.cast_nonneg M
    linarith
  have h := AdmissibleShortExplicitFrequency.order_saving
    (max (AdmissibleShortFiniteRestriction.modulusOrder M) 3)
    ((M:ℝ)+AdmissibleShortFiniteRestriction.modulusOrder M+12)
  unfold AdmissibleShortFiniteRestriction.frequencyExponent AdmissibleShortFiniteBlocks.frequencyOrder
  simp only [max_eq_left hL,max_eq_left (by linarith : 3≤AdmissibleShortFiniteRestriction.modulusOrder M+2)] at h ⊢
  linarith

end DirichletWeylBound.AdmissibleShortWeightedFrequency
