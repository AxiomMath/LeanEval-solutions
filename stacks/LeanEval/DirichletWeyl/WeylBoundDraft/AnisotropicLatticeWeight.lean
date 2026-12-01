module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SumIntegralComparisons

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace DirichletWeylBound.AnisotropicLatticeWeight

def line (a : ℝ) (m : ℤ) : ℝ := 1/(1+|a*(m:ℝ)|)^2

def weight (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : ℝ := ∏i,line (a i) (m i)

lemma line_nonneg (a : ℝ) (m : ℤ) : 0≤line a m := by unfold line;positivity

lemma nonneg (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : 0≤weight a m :=
  Finset.prod_nonneg (fun i _ => line_nonneg (a i) (m i))

lemma line_bound : ∃C : ℝ,0<C ∧ ∀a : ℝ,0<a →
    Summable (line a) ∧ (∑' m,line a m)≤C*(1+1/a) := by
  let M : ℝ := |∫v : ℝ,ShortSmallTail.kernel v|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨1+2*M,by positivity,?_⟩
  intro a ha
  let f : ℝ → ℝ := fun v => ShortSmallTail.kernel (a*v)
  have hi : Integrable f := ShortSmallTail.integrable_kernel.comp_mul_left' ha.ne'
  have hn (v : ℝ) : 0≤f v := ShortSmallTail.kernel_nonneg _
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    change 0≤x at hx
    change 0≤y at hy
    simp only [f,ShortSmallTail.kernel,abs_of_nonneg (mul_nonneg ha.le hx),abs_of_nonneg (mul_nonneg ha.le hy)]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hs := hanti.summable_of_integrableOn_Ioi_zero hi.integrableOn (fun v _ => hn v)
  have hsum := hanti.tsum_le_integral hi.integrableOn (fun v _ => hn v)
  have htail := hanti.tsum_add_one_le_integral hi.integrableOn (fun v _ => hn v)
  have hm : (∫v in Ioi (0:ℝ),f v)≤M/a := by
    calc
      _ ≤ ∫v : ℝ,f v := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
      _ = (∫v : ℝ,ShortSmallTail.kernel v)/a := by
        dsimp [f]
        rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [M];linarith [le_abs_self (∫v : ℝ,ShortSmallTail.kernel v)]) ha.le
  have hnatur : (fun n : ℕ => line a (n:ℤ))=fun n : ℕ => f n := by
    funext n
    simp only [line,f,ShortSmallTail.kernel,Int.cast_natCast]
  have hneg : (fun n : ℕ => line a (-(n+1)))=fun n : ℕ => f (n+1:ℕ) := by
    funext n
    simp only [line,f,ShortSmallTail.kernel,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,mul_neg,abs_neg]
  have hs₁ : Summable (fun n : ℕ => line a (n:ℤ)) := by rw [hnatur];exact hs
  have hs₂ : Summable (fun n : ℕ => line a (-(n+1))) := by rw [hneg];exact (summable_nat_add_iff 1).mpr hs
  refine ⟨hs₁.of_nat_of_neg_add_one hs₂,?_⟩
  rw [tsum_of_nat_of_neg_add_one hs₁ hs₂,hnatur,hneg]
  have hz : f 0=1 := by simp [f,ShortSmallTail.kernel]
  rw [hz] at hsum
  calc
    _ ≤ (1+M/a)+M/a := add_le_add (hsum.trans (add_le_add_right hm 1)) (htail.trans hm)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,one_mul]
      nlinarith [inv_pos.mpr ha]

/-- Uniform anisotropic lattice mass, paying one scale factor per coordinate. -/
theorem mass_bound : ∃C : ℝ,0<C ∧ ∀a : Fin 3 → ℝ,(∀i,0<a i) →
    Summable (weight a) ∧ (∑'m,weight a m)≤C*∏i,(1+1/a i) := by
  obtain ⟨C,hC,hb⟩ := line_bound
  refine ⟨C^3,by positivity,?_⟩
  intro a ha
  have hs (i : Fin 3) := (hb (a i) (ha i)).1
  have hs12 := (hs 1).mul_of_nonneg (hs 2) (line_nonneg _) (line_nonneg _)
  have hs012 := (hs 0).mul_of_nonneg hs12 (line_nonneg _) (fun p => mul_nonneg (line_nonneg _ _) (line_nonneg _ _))
  let e : (Fin 3 → ℤ) → ℤ × ℤ × ℤ := fun m => (m 0,m 1,m 2)
  have he : Function.Injective e := by
    intro m n h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    funext i
    fin_cases i <;> assumption
  have hw : Summable (weight a) := by
    change Summable (fun m => weight a m)
    simpa only [Function.comp_def,e,weight,Fin.prod_univ_three,mul_assoc] using hs012.comp_injective he
  refine ⟨hw,?_⟩
  have hle := hw.tsum_le_tsum_of_inj e he
    (fun p _ => mul_nonneg (line_nonneg _ _) (mul_nonneg (line_nonneg _ _) (line_nonneg _ _)))
    (fun m => by simp only [weight,Fin.prod_univ_three,e];ring_nf;exact le_rfl) hs012
  calc
    _ ≤ ∑'p : ℤ × ℤ × ℤ,line (a 0) p.1*(line (a 1) p.2.1*line (a 2) p.2.2) := hle
    _ = (∑'m,line (a 0) m)*((∑'m,line (a 1) m)*(∑'m,line (a 2) m)) := by
      rw [←(hs 0).tsum_mul_tsum hs12 hs012,←(hs 1).tsum_mul_tsum (hs 2) hs12]
    _ ≤ (C*(1+1/a 0))*((C*(1+1/a 1))*(C*(1+1/a 2))) := by
      have hp (i : Fin 3) : 0≤∑'m,line (a i) m := tsum_nonneg (line_nonneg _)
      have hc (i : Fin 3) : 0≤C*(1+1/a i) := by have hai := ha i;positivity
      exact mul_le_mul (hb _ (ha 0)).2
        (mul_le_mul (hb _ (ha 1)).2 (hb _ (ha 2)).2 (hp 2) (hc 1))
        (mul_nonneg (hp 1) (hp 2)) (hc 0)
    _ = _ := by rw [Fin.prod_univ_three];ring

end DirichletWeylBound.AnisotropicLatticeWeight
