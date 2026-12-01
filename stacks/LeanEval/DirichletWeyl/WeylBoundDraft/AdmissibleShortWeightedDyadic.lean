module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssemblyTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortWeightedDyadic
open Complex Real
open AdmissibleShortAssemblyTail AdmissibleShortAssembly AdmissibleShortDyadicWindow DyadicTailSummation DyadicTailMajorant
open AdmissibleShortDyadicTail DyadicTailModuli

/-- Actual 2/d and coprimality are restored before summing all bounded literal moduli. -/
theorem exists_finite_error (M L : ℝ)(hM : 0<M)(hL : 0≤L) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀(b : Bool)(ω : ℕ→ℝ),(∀r,|ω r|≤1) →
    ‖(∑r∈moduli q ((q:ℝ)*T) L,(ω r:ℂ)*∑'v,block (r:=r+1) χ T Δ b v)-
      ∑r∈moduli q ((q:ℝ)*T) L,(ω r:ℂ)*∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v‖≤C*((q:ℝ)*T)^(-M) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortDyadicFiniteTail.exists_term_sum_bound M L 1 hM hL (by norm_num)
  obtain ⟨D,hD,hd⟩ := AdmissibleShortDyadicTail.exists_term_tail M 1 hM (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b ω hω
  have hs (r : ℕ) := (hd q (r+1) χ T Δ hΔ hDT hQ b).1
  have he := (hb q χ T Δ hΔ hDT hQ b).2
  rw [Summable.tsum_finsetSum (fun r _ => hs r)] at he
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,‖(ω r:ℂ)*((∑'v,block (r:=r+1) χ T Δ b v)-
        ∑v∈good ((q:ℝ)*T),block (r:=r+1) χ T Δ b v)‖ := norm_sum_le _ _
    _ ≤ ∑r∈moduli q ((q:ℝ)*T) L,2*∑'v,tail ((q:ℝ)*T) 1 (termMass (r:=r+1) χ T Δ b) v :=
      Finset.sum_le_sum (fun r _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hω r)).trans
          (fixed_error χ b hΔ (by nlinarith) hQ (hs r)))
    _ = 2*∑r∈moduli q ((q:ℝ)*T) L,∑'v,tail ((q:ℝ)*T) 1 (termMass (r:=r+1) χ T Δ b) v := (Finset.mul_sum ..).symm
    _ ≤ _ := by nlinarith

end DirichletWeylBound.AdmissibleShortWeightedDyadic
