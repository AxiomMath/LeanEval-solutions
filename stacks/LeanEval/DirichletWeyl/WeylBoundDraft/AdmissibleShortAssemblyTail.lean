module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWindow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAssemblyTail
open AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailSummation DyadicTailMajorant
open AdmissibleShortDyadicTail DyadicTailModuli

/-- Finite-window error in a genuinely absolutely convergent complex series. -/
lemma remainder_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι→ℂ} {g : ι→ℝ}
    (hf : Summable f) (hg : Summable g) (hfg : ∀i, ‖if i∈s then 0 else f i‖≤g i) :
    ‖(∑'i,f i)-∑i∈s,f i‖≤∑'i,g i := by
  classical
  have he : (∑'i,f i)=(∑i∈s,f i)+∑'i,if i∈s then 0 else f i := by
    rw [←hf.sum_add_tsum_compl (s:=s),tsum_subtype]
    simp only [Set.indicator,Set.mem_compl_iff,Finset.mem_coe,ite_not]
  have hn := hg.of_nonneg_of_le (fun i => norm_nonneg (if i∈s then 0 else f i)) hfg
  rw [he,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hfg hg)

lemma coefficient_eq (d : ℕ) : PrimalOuterDecay.coefficient d=2*(d:ℝ)⁻¹ := by
  unfold PrimalOuterDecay.coefficient
  ring

lemma norm_block_le {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(b : Bool)(v : Index) :
    ‖block (r:=r) χ T Δ b v‖≤2*((v.1+1:ℕ):ℝ)⁻¹*termMass (r:=r) χ T Δ b v := by
  have hm := (AdmissibleShortDyadicPoisson.absolute_summability (r:=r) χ T hΔ
    (by positivity : (0:ℝ)<(v.1+1:ℕ)) v.2 b).2
  unfold block
  split_ifs
  · rw [norm_mul,coefficient_eq,Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hm) (by positivity)
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => norm_nonneg _))

lemma fixed_error {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool){T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hQ : 2≤(q:ℝ)*T)
    (hs : Summable (tail ((q:ℝ)*T) 1 (termMass (r:=r) χ T Δ b))) :
    ‖(∑'v,block (r:=r) χ T Δ b v)-∑v∈good ((q:ℝ)*T),block (r:=r) χ T Δ b v‖≤
      2*∑'v,tail ((q:ℝ)*T) 1 (termMass (r:=r) χ T Δ b) v := by
  rw [←tsum_mul_left]
  apply remainder_bound _ (summable_blocks_norm χ b hΔ hDT).of_norm (hs.mul_left 2)
  intro v
  by_cases hv : v∈good ((q:ℝ)*T)
  · simp only [hv,ite_true,norm_zero]
    exact mul_nonneg (by norm_num) (tail_nonneg (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) v)
  · have hb : bad ((q:ℝ)*T) 1 v := Classical.not_not.mp (fun hn => hv ((mem_good hQ v).mpr hn))
    simp only [hv,ite_false,tail,hb,ite_true]
    exact (norm_block_le χ T (zero_lt_one.trans_le hΔ) b v).trans_eq (by ring)

/-- Actual 2/d and coprimality are restored before summing all bounded literal moduli. -/
theorem exists_finite_error (M L : ℝ)(hM : 0<M)(hL : 0≤L) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
    ‖(∑r∈moduli q ((q:ℝ)*T) L,∑'v,block (r:=r+1) χ T Δ b v)-
      ∑r∈moduli q ((q:ℝ)*T) L,∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v‖≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortDyadicFiniteTail.exists_term_sum_bound M L 1 hM hL (by norm_num)
  obtain ⟨D,hD,hd⟩ := AdmissibleShortDyadicTail.exists_term_tail M 1 hM (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  have hs (r : ℕ) := (hd q (r+1) χ T Δ hΔ hDT hQ b).1
  have he := (hb q χ T Δ hΔ hDT hQ b).2
  rw [Summable.tsum_finsetSum (fun r _ => hs r)] at he
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,‖(∑'v,block (r:=r+1) χ T Δ b v)-
        ∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v‖ := norm_sum_le _ _
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,2*∑'v,tail ((q:ℝ)*T) 1 (termMass (r:=r+1) χ T Δ b) v :=
      Finset.sum_le_sum (fun r _ => fixed_error χ b hΔ (by nlinarith) hQ (hs r))
    _ = 2*∑r∈moduli q ((q:ℝ)*T) L,∑'v,tail ((q:ℝ)*T) 1 (termMass (r:=r+1) χ T Δ b) v := (Finset.mul_sum ..).symm
    _ ≤ _ := by nlinarith

end DirichletWeylBound.AdmissibleShortAssemblyTail
