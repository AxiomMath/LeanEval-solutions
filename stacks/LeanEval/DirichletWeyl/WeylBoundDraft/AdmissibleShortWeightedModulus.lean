module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssemblyModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortWeightedModulus
open Complex Real AdmissibleShortAssembly

/-- Actual full Poisson blocks with arbitrary bounded modulus weights in the original
large-modulus tail. This is a bound before any spectral projection. -/
theorem exists_bound : ∃C : ℝ,0<C ∧ ∀(M : ℕ){q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ : ℝ),1≤Δ → Δ≤T → ∀(S : Finset ℕ)(ω : ℕ→ℝ),
    (∀r,|ω r|≤1) →
    (∀r∈S,ω r≠0 → ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*(r+1):ℕ):ℝ)) →
    ‖∑r∈S,(ω r:ℂ)*∑'v,block (r:=r+1) χ T Δ b v‖≤C*((q:ℝ)*T)^(-(M:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortModulus.exists_tail_bound
  refine ⟨C,hC,?_⟩
  intro M q iq χ b T Δ hΔ hDT S ω hω hsupport
  have hs := AdmissibleShortModulus.summable_tail_norm χ b hΔ hDT M
  let f : ℕ+→ℝ := fun r=>∑'v : PrimalPositiveLattice.Index,‖AdmissibleShortModulus.tail χ b T Δ M (r,v)‖
  have hf : Summable f := hs.prod
  have hg : Summable (fun r : ℕ=>f (positiveEquiv r)) := hf.comp_injective positiveEquiv.injective
  have hbound (r : ℕ)(hr : r∈S) : ‖(ω r:ℂ)*∑'v,block (r:=r+1) χ T Δ b v‖≤f (positiveEquiv r) := by
    by_cases hzero : ω r=0
    · simp only [hzero,Complex.ofReal_zero,zero_mul,norm_zero]
      exact tsum_nonneg (fun _=>norm_nonneg _)
    · have hlarge := hsupport r hr hzero
      have he : (∑'v,block (r:=r+1) χ T Δ b v)=
          ∑'v : PrimalPositiveLattice.Index,AdmissibleShortModulus.tail χ b T Δ M (positiveEquiv r,v) := by
        rw [←fixed_eq_blocks χ b hΔ hDT]
        change (∑'v : PrimalPositiveLattice.Index,AdmissibleShortPrimal.fixedTerm (r:=r+1) χ b T Δ v)=
          ∑'v : PrimalPositiveLattice.Index,if ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M<((q*(r+1):ℕ):ℝ)
            then AdmissibleShortPrimal.fixedTerm (r:=r+1) χ b T Δ v else 0
        simp only [hlarge,ite_true]
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hω r)).trans
        (norm_tsum_le_tsum_norm (hs.prod_factor (positiveEquiv r)))
  calc
    _ ≤ ∑r∈S,f (positiveEquiv r) := (norm_sum_le _ _).trans (Finset.sum_le_sum hbound)
    _ ≤ ∑'r : ℕ,f (positiveEquiv r) := hg.sum_le_tsum S (fun _ _=>tsum_nonneg (fun _=>norm_nonneg _))
    _ = ∑'r : ℕ+,f r := positiveEquiv.tsum_eq f
    _ = ∑'v,‖AdmissibleShortModulus.tail χ b T Δ M v‖ := hs.tsum_prod.symm
    _ ≤ _ := (hc M χ b T Δ hΔ hDT).1

end DirichletWeylBound.AdmissibleShortWeightedModulus
