module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssemblyTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortExplicitFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortFiniteBlocks
open AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailModuli

/-- Exact retained block: both arithmetic factors and the entire finite frequency cube. -/
def finiteBlock {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T Δ : ℝ)(N : ℕ)(b : Bool)(v : DyadicTailSummation.Index) : ℂ :=
  if (v.1+1).Coprime q then (PrimalOuterDecay.coefficient (v.1+1):ℂ)*
    ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(N:ℝ)),
      AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m else 0

def frequencyOrder (M L : ℝ) : ℕ := AdmissibleShortExplicitFrequency.order (max L 3) (M+L+12)

lemma scales_bound {Q L : ℝ}(hQ : 2≤Q){v : DyadicTailSummation.Index}(hv : v∈good Q) :
    ∀i,DyadicPoisson.scales v.2 i≤Q^(max L 3) := by
  obtain ⟨_,hx,hy,hz⟩ := inside_bounds hQ ((mem_good hQ v).mp hv)
  have he : Q^3≤Q^(max L 3) := by
    rw [←Real.rpow_natCast Q 3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  intro i
  fin_cases i
  · exact hx.trans he
  · exact hy.trans he
  · exact hz.trans he

/-- Finite modulus and spatial windows admit one explicit full-frequency cutoff. -/
theorem exists_frequency_error (M L : ℝ)(hL : 0≤L) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
    ‖(∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)-
      ∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyOrder M L) b v‖≤
        C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortExplicitFrequency.exists_error (max L 3) (M+L+12) (le_trans hL (le_max_left ..))
  refine ⟨32*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hT : 1≤T := by nlinarith
  have hp (r : ℕ)(hr : r∈moduli q ((q:ℝ)*T) L)(v : DyadicTailSummation.Index)(hv : v∈good ((q:ℝ)*T)) :
      ‖block (r:=r+1) χ T Δ b v-finiteBlock (r:=r+1) χ T Δ (frequencyOrder M L) b v‖≤
        2*C*((q:ℝ)*T)^(-(M+L+12)) := by
    have hc : ((q*(r+1):ℕ):ℝ)≤((q:ℝ)*T)^(max L 3) :=
      ((mem_moduli (NeZero.one_le : 1≤q) hQ0.le).mp hr).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..))
    have hh := hb q (r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 hT hΔ hDT (by positivity) hc (scales_bound hQ hv) b
    unfold block finiteBlock
    split_ifs
    · rw [←mul_sub,norm_mul,AdmissibleShortAssemblyTail.coefficient_eq,Complex.norm_of_nonneg (by positivity)]
      have hd : ((v.1+1:ℕ):ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le v.1))
      calc
        _ ≤ (2*((v.1+1:ℕ):ℝ)⁻¹)*(C*((q:ℝ)*T)^(-(M+L+12))) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ 2*(C*((q:ℝ)*T)^(-(M+L+12))) := by gcongr; linarith
        _ = _ := by ring
    · simp only [sub_self,norm_zero]
      positivity
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,‖(∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)-
        ∑v∈good ((q:ℝ)*T),finiteBlock (r:=r+1) χ T Δ (frequencyOrder M L) b v‖ := norm_sum_le _ _
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),2*C*((q:ℝ)*T)^(-(M+L+12)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [←Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v hv => hp r hr v hv))
    _ = (moduli q ((q:ℝ)*T) L).card*((good ((q:ℝ)*T)).card*(2*C*((q:ℝ)*T)^(-(M+L+12)))) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((q:ℝ)*T)^L*(16*((q:ℝ)*T)^12*(2*C*((q:ℝ)*T)^(-(M+L+12)))) := by
      gcongr
      · exact DyadicTailModuli.card_le q hQ0.le
      · exact AdmissibleShortDyadicWindow.card_le hQ
    _ = _ := by
      rw [←Real.rpow_natCast ((q:ℝ)*T) 12]
      have he : ((q:ℝ)*T)^L*((q:ℝ)*T)^(12:ℝ)*((q:ℝ)*T)^(-(M+L+12))=((q:ℝ)*T)^(-M) := by
        rw [←Real.rpow_add hQ0,←Real.rpow_add hQ0]
        congr 1
        ring
      calc
        _ = 32*C*(((q:ℝ)*T)^L*((q:ℝ)*T)^(12:ℝ)*((q:ℝ)*T)^(-(M+L+12))) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.AdmissibleShortFiniteBlocks
