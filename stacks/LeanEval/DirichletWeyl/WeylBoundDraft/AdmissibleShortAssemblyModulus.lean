module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAssemblyTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAssemblyModulus
open AdmissibleShortAssembly DyadicTailModuli

/-- The frozen literal modulus cutoff is exactly a finite sum of the genuine Poisson blocks. -/
theorem restriction_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)
    {T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(M : ℕ) :
    (∑'v,AdmissibleShortModulus.restriction χ b T Δ M v)=
      ∑r∈moduli q ((q:ℝ)*T) (ShortModulusScalar.cutoffExponent M:ℝ),∑'v,block (r:=r+1) χ T Δ b v := by
  have hQ : 0≤(q:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  let f : ℕ+→ℂ := fun r => ∑'v,AdmissibleShortModulus.restriction χ b T Δ M (r,v)
  calc
    _ = ∑'r : ℕ+,f r := (AdmissibleShortModulus.summable_restriction χ b hΔ hDT M).tsum_prod
    _ = ∑'r : ℕ,f (positiveEquiv r) := (positiveEquiv.tsum_eq f).symm
    _ = ∑r∈moduli q ((q:ℝ)*T) (ShortModulusScalar.cutoffExponent M:ℝ),f (positiveEquiv r) := by
      apply tsum_eq_sum
      intro r hr
      have hn : ¬((q*(r+1):ℕ):ℝ)≤((q:ℝ)*T)^(ShortModulusScalar.cutoffExponent M:ℝ) :=
        fun h => hr ((mem_moduli (NeZero.one_le : 1≤q) hQ).mpr h)
      change (∑'v : PrimalPositiveLattice.Index,if ((q*(r+1):ℕ):ℝ)≤
        ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M then _ else 0)=0
      simp only [←Real.rpow_natCast ((q:ℝ)*T) (ShortModulusScalar.cutoffExponent M),hn,ite_false,tsum_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have hc := (mem_moduli (NeZero.one_le : 1≤q) hQ).mp hr
      change (∑'v : PrimalPositiveLattice.Index,if ((q*(r+1):ℕ):ℝ)≤
        ((q:ℝ)*T)^ShortModulusScalar.cutoffExponent M then
          AdmissibleShortPrimal.fixedTerm (r:=r+1) χ b T Δ v else 0)=_
      simp only [←Real.rpow_natCast ((q:ℝ)*T) (ShortModulusScalar.cutoffExponent M),hc,ite_true]
      exact fixed_eq_blocks χ b hΔ hDT

end DirichletWeylBound.AdmissibleShortAssemblyModulus
