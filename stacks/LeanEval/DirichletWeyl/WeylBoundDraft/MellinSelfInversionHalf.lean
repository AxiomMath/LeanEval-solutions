module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinSelfInversionHalf
open Complex MeasureTheory Set

/-- At exponent zero, multiplicative inversion equates the actual two open halves. -/
lemma halves (F : ℝ→ℂ) (hF : ∀t : ℝ,0<t → F (1/t)=F t) :
    (∫ t : ℝ in Ioi 0,(t:ℂ)⁻¹*(Iio (1:ℝ)).indicator F t)=
      ∫ t : ℝ in Ioi 0,(t:ℂ)⁻¹*(Ioi (1:ℝ)).indicator F t := by
  classical
  have h := mellin_comp_rpow ((Ioi (1:ℝ)).indicator F) (0:ℂ) (-1:ℝ)
  simp only [mellin,Real.rpow_neg_one,zero_sub,Complex.cpow_neg_one,
    abs_neg,abs_one,inv_one,one_smul,zero_div,smul_eq_mul] at h
  rw [←h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hi : 1<t⁻¹ ↔ t<1 := one_lt_inv₀ ht
  have hf : F t⁻¹=F t := by simpa only [one_div] using hF t ht
  dsimp only
  by_cases hlt : t<1 <;> simp only [Set.indicator,Set.mem_Iio,Set.mem_Ioi,hi,hlt,↓reduceIte,hf]

/-- A convergent self-invariant multiplicative integral is twice its genuine upper tail.
The split point is retained as a null singleton, not removed from a series. -/
lemma integral_eq_twice (F : ℝ→ℂ)
    (hi : IntegrableOn (fun t : ℝ=>(t:ℂ)⁻¹*F t) (Ioi 0))
    (hF : ∀t : ℝ,0<t → F (1/t)=F t) :
    (∫ t : ℝ in Ioi 0,(t:ℂ)⁻¹*F t)=2*∫ t : ℝ in Ioi 1,(t:ℂ)⁻¹*F t := by
  classical
  let g : ℝ→ℂ := fun t=>(t:ℂ)⁻¹*F t
  have hu : IntegrableOn ((Ioi (1:ℝ)).indicator g) (Ioi 0) := hi.indicator measurableSet_Ioi
  have hl : IntegrableOn ((Iio (1:ℝ)).indicator g) (Ioi 0) := hi.indicator measurableSet_Iio
  have hn : ∀ᵐ t : ℝ,t≠1 := by rw [ae_iff];simp
  have hs : (fun t : ℝ=>g t)=ᵐ[volume.restrict (Ioi 0)]
      (fun t=> (Ioi (1:ℝ)).indicator g t+(Iio (1:ℝ)).indicator g t) := by
    filter_upwards [ae_restrict_of_ae hn] with t ht
    by_cases h : 1<t
    · simp only [Set.indicator,Set.mem_Ioi,Set.mem_Iio,h,not_lt.mpr h.le,↓reduceIte,add_zero]
    · have ht' : t<1 := lt_of_le_of_ne (not_lt.mp h) ht
      simp only [Set.indicator,Set.mem_Ioi,Set.mem_Iio,h,ht',↓reduceIte,zero_add]
  have hm (S : Set ℝ) (t : ℝ) : (t:ℂ)⁻¹*S.indicator F t=S.indicator g t := by
    classical
    by_cases ht : t∈S <;> simp [Set.indicator,ht,g]
  have he := halves F hF
  simp only [hm] at he
  rw [integral_congr_ae hs,integral_add hu hl,he]
  have hupper : (∫ t : ℝ in Ioi 0,(Ioi (1:ℝ)).indicator g t)=∫ t : ℝ in Ioi 1,g t := by
    rw [setIntegral_indicator measurableSet_Ioi]
    rw [Set.inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]
  rw [hupper]
  ring

end DirichletWeylBound.MellinSelfInversionHalf
