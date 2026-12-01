module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhDyadicMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhInwardPartition
open SinhDyadicMass

lemma window_difference (n : ℕ)(v : ℝ) :
    DyadicPartition.window (v/radius n)=DyadicPartition.cutoff (v/radius n)-DyadicPartition.cutoff (v/radius (n+1)) := by
  rw [DyadicPartition.window,radius_succ]
  congr 2
  ring

/-- Exact inward telescoping leaves the outer cutoff and the final inner cutoff visible. -/
lemma sum_window (N : ℕ)(v : ℝ) :
    (∑n∈Finset.range N,SinhShellCutoff.window (v/radius n))=
      (DyadicPartition.cutoff (2*v):ℂ)-(DyadicPartition.cutoff (v/radius N):ℂ) := by
  have hh : (∑n∈Finset.range N,DyadicPartition.window (v/radius n))=
      DyadicPartition.cutoff (v/radius 0)-DyadicPartition.cutoff (v/radius N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih,window_difference];ring
  have hzero : v/radius 0=2*v := by rw [radius_zero]; ring
  rw [hzero] at hh
  simp only [SinhShellCutoff.window,←Complex.ofReal_sum,←Complex.ofReal_sub,hh]

/-- The original nearzero cutoff kills the final inner term under its true radius condition. -/
lemma inner_zero {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ : ℝ){X R : ℝ}
    (hX : 0<X)(hR : 0<R)(m : Fin 3→ℝ)(N : ℕ)(hN : 2*X*radius N≤R){v : ℝ}(hv : 0≤v) :
    (DyadicPartition.cutoff (v/radius N):ℂ)*
      AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R m v=0 := by
  by_cases hc : DyadicPartition.cutoff (v/radius N)=0
  · rw [hc,Complex.ofReal_zero,zero_mul]
  · have hv2 : v/radius N<2 := lt_of_not_ge (fun h=>hc (DyadicPartition.cutoff_zero h))
    have hvr : v<2*radius N := (div_lt_iff₀ (radius_pos N)).mp hv2
    have hsmall : |v|≤R/X := by
      rw [abs_of_nonneg hv]
      apply (le_div_iff₀ hX).mpr
      nlinarith only [hvr,hN,hX]
    have hn := AdmissibleShortSinhPartition.nearCutoff_one hX hR hsmall
    simp only [AdmissibleShortSinhPartition.retained,hn,sub_self,zero_mul,mul_zero]

/-- The original retained positive-v integrand is a finite sum of genuine shells plus its
literal outer physical-v remainder; the nearzero radius R is unchanged. -/
lemma retained_split {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ : ℝ){X R : ℝ}
    (hX : 0<X)(hR : 0<R)(m : Fin 3→ℝ)(N : ℕ)(hN : 2*X*radius N≤R){v : ℝ}(hv : 0≤v) :
    AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R m v=
      (1-(DyadicPartition.cutoff (2*v):ℂ))*AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R m v+
      ∑n∈Finset.range N,SinhShellCutoff.window (v/radius n)*
        AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R m v := by
  rw [←Finset.sum_mul,sum_window]
  simp only [sub_mul,inner_zero χ T Δ Y₁ Y₂ σ hX hR m N hN hv,sub_zero,one_mul]
  ring

end DirichletWeylBound.SinhInwardPartition
