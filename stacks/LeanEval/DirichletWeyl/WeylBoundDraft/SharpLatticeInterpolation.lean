module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRadialMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SummableInterpolation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SharpLatticeInterpolation
open AnisotropicRadialMass

lemma scaled_pointwise {p P r F A B : ℝ} (hp : 0<p) (hP : 0<P) (hr : 0≤r)
    (hF : 0≤F) (hA : 0≤A) (hB : 0≤B) (hFA : F≤A) (hFB : F≤B*(1+r)^(-p)) :
    F≤2^p*(A+B/P^p)*(1+r/P)^(-p) := by
  have hb : 0<1+r/P := by positivity
  have hb' : 0<1+r := by positivity
  have hc : (1+r/P)^p*F≤2^p*(A+B/P^p) := by
    by_cases hsmall : r≤P
    · have hbase : 1+r/P≤2 := by have h := (div_le_one hP).mpr hsmall;linarith
      calc
        _ ≤ 2^p*A := mul_le_mul (Real.rpow_le_rpow hb.le hbase hp.le) hFA hF (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hbase : 1+r/P≤(2/P)*(1+r) := by
        apply (le_of_mul_le_mul_right ?_ hP)
        field_simp
        linarith
      calc
        _ ≤ ((2/P)*(1+r))^p*(B*(1+r)^(-p)) :=
          mul_le_mul (Real.rpow_le_rpow hb.le hbase hp.le) hFB hF (by positivity)
        _ = 2^p*(B/P^p) := by
          rw [Real.mul_rpow (by positivity) hb'.le,Real.div_rpow (by norm_num) hP.le,
            Real.rpow_neg hb'.le]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)
  calc
    F = ((1+r/P)^p*F)*(1+r/P)^(-p) := by rw [Real.rpow_neg hb.le];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma threshold_power {p A B : ℝ} (_hp : 0<p) (hA : 0<A) (hB : 0<B) :
    A*((B/A)^(1/p))^3=A^(1-3/p)*B^(3/p) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (div_pos hB hA).le]
  norm_num only [Nat.cast_ofNat]
  rw [show (1/p)*(3:ℝ)=3/p by ring,Real.div_rpow hB.le hA.le,Real.rpow_sub hA,Real.rpow_one]
  ring

/-- Sharp three-dimensional summation of two competing bounds, including vanishing bounds. -/
theorem sum_bound (p : ℝ) (hp : 3<p) : ∃C : ℝ,0<C ∧
    ∀(A B : ℝ),0≤A → 0≤B → ∀a : Fin 3 → ℝ,(∀i,0<a i) →
    ∀f : (Fin 3 → ℤ) → ℝ,(∀m,0≤f m) → (∀m,f m≤A) →
      (∀m,f m≤B*weight p 1 a m) → Summable f ∧
        (∑'m,f m)≤C*A^(1-3/p)*B^(3/p)*∏i,(1+1/a i) := by
  obtain ⟨C,hC,hb⟩ := mass_bound p hp
  have hp0 : 0<p := by linarith
  have ht : 0<3/p := div_pos (by norm_num) hp0
  have ht1 : 3/p<1 := (div_lt_one hp0).mpr hp
  have htwo : 1≤(2:ℝ)^p := Real.one_le_rpow (by norm_num) hp0.le
  refine ⟨2^p*2*C,by positivity,?_⟩
  intro A B hA hB a ha f hf hfa hfb
  have hprod : 0≤∏i,(1+1/a i) := Finset.prod_nonneg (fun i _ => by have hai:=ha i;positivity)
  by_cases hAz : A=0
  · have hfz : f=0 := by funext m;change f m=0;exact le_antisymm (by simpa only [hAz] using hfa m) (hf m)
    subst f
    refine ⟨summable_zero,?_⟩
    simp only [Pi.zero_apply,tsum_zero]
    positivity
  have hApos : 0<A := lt_of_le_of_ne hA (Ne.symm hAz)
  by_cases hBA : B≤A
  · obtain ⟨hs,hh⟩ := hb 1 (by norm_num) a ha
    have hdom := hs.mul_left B
    have hsf := hdom.of_nonneg_of_le hf hfb
    have hBI : B≤A^(1-3/p)*B^(3/p) := by
      have hi := SummableInterpolation.pointwise hB hA hB (by norm_num : (0:ℝ)≤1)
        (show 1<p/3 by linarith) hBA (by simp : B≤B*(1:ℝ)^(p/3))
      simpa only [one_mul,mul_one,show 1/(p/3)=3/p by field_simp] using hi
    refine ⟨hsf,?_⟩
    calc
      _ ≤ ∑'m,B*weight p 1 a m := hsf.tsum_le_tsum hfb hdom
      _ = B*(∑'m,weight p 1 a m) := hs.tsum_mul_left B
      _ ≤ B*(C*∏i,(1+1/a i)) := mul_le_mul_of_nonneg_left hh hB
      _ ≤ (A^(1-3/p)*B^(3/p))*(C*∏i,(1+1/a i)) := mul_le_mul_of_nonneg_right hBI (by positivity)
      _ ≤ _ := by
        have hconst : C≤2^p*2*C := by nlinarith
        calc
          _ = C*A^(1-3/p)*B^(3/p)*∏i,(1+1/a i) := by ring
          _ ≤ _ := by gcongr
  · have hBpos : 0<B := hApos.trans (lt_of_not_ge hBA)
    let P : ℝ := (B/A)^(1/p)
    have hPpos : 0<P := Real.rpow_pos_of_pos (div_pos hBpos hApos) _
    have hP : 1≤P := Real.one_le_rpow ((le_div_iff₀ hApos).mpr (by linarith)) (by positivity)
    have hPP : P^p=B/A := by
      dsimp [P]
      rw [←Real.rpow_mul (div_pos hBpos hApos).le,one_div_mul_cancel hp0.ne',Real.rpow_one]
    have hBP : B/P^p=A := by rw [hPP];field_simp
    obtain ⟨hs,hh⟩ := hb P hPpos a ha
    have hdom := hs.mul_left (2^p*(A+B/P^p))
    have hle (m : Fin 3 → ℤ) : f m≤2^p*(A+B/P^p)*weight p P a m := by
      apply scaled_pointwise hp0 hPpos (norm_nonneg _) (hf m) hA hB (hfa m)
      simpa only [weight,div_one] using hfb m
    have hsf := hdom.of_nonneg_of_le hf hle
    refine ⟨hsf,?_⟩
    calc
      _ ≤ ∑'m,2^p*(A+B/P^p)*weight p P a m := hsf.tsum_le_tsum hle hdom
      _ = 2^p*(A+B/P^p)*(∑'m,weight p P a m) := hs.tsum_mul_left _
      _ ≤ 2^p*(A+B/P^p)*(C*∏i,(1+P/a i)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ 2^p*(A+B/P^p)*(C*(P^3*∏i,(1+1/a i))) := by
        gcongr
        exact scale_product hP a ha
      _ = (2^p*2*C)*(A*P^3)*∏i,(1+1/a i) := by rw [hBP];ring
      _ = _ := by rw [threshold_power hp0 hApos hBpos];ring

/-- Literal minimum version of the generic sharp lattice estimate. -/
theorem min_sum_bound (p : ℝ) (hp : 3<p) : ∃C : ℝ,0<C ∧
    ∀(A B : ℝ),0≤A → 0≤B → ∀a : Fin 3 → ℝ,(∀i,0<a i) →
      Summable (fun m => min A (B*weight p 1 a m)) ∧
      (∑'m,min A (B*weight p 1 a m))≤C*A^(1-3/p)*B^(3/p)*∏i,(1+1/a i) := by
  obtain ⟨C,hC,hb⟩ := sum_bound p hp
  refine ⟨C,hC,?_⟩
  intro A B hA hB a ha
  exact hb A B hA hB a ha _ (fun m => le_min hA (mul_nonneg hB (nonneg p (by norm_num) a m)))
    (fun m => min_le_left _ _) (fun m => min_le_right _ _)

end DirichletWeylBound.SharpLatticeInterpolation
