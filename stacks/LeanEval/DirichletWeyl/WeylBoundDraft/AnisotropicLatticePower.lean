module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SumIntegralComparisons

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace DirichletWeylBound.AnisotropicLatticePower

def kernel (s v : ℝ) : ℝ := (1+|v|)^(-s)

lemma integrable_kernel (s : ℝ) (hs : 1<s) : Integrable (kernel s) := by
  change Integrable (fun v : ℝ => (1+|v|)^(-s))
  simpa only [Real.norm_eq_abs,Module.finrank_self] using
    (integrable_one_add_norm (E:=ℝ) (μ:=volume) (by simpa using hs))

def line (s a : ℝ) (m : ℤ) : ℝ := kernel s (a*(m:ℝ))

def weight (s : ℝ) (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : ℝ := ∏i,line s (a i) (m i)

lemma line_nonneg (s a : ℝ) (m : ℤ) : 0≤line s a m := by unfold line kernel;positivity

lemma nonneg (s : ℝ) (a : Fin 3 → ℝ) (m : Fin 3 → ℤ) : 0≤weight s a m :=
  Finset.prod_nonneg (fun i _ => line_nonneg s (a i) (m i))

lemma line_bound (s : ℝ) (hs : 1<s) : ∃C : ℝ,0<C ∧ ∀a : ℝ,0<a →
    Summable (line s a) ∧ (∑' m,line s a m)≤C*(1+1/a) := by
  let M : ℝ := |∫v : ℝ,kernel s v|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨1+2*M,by positivity,?_⟩
  intro a ha
  let f : ℝ → ℝ := fun v => kernel s (a*v)
  have hi : Integrable f := (integrable_kernel s hs).comp_mul_left' ha.ne'
  have hn (v : ℝ) : 0≤f v := by dsimp [f,kernel];positivity
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    change 0≤x at hx
    change 0≤y at hy
    simp only [f,kernel,abs_of_nonneg (mul_nonneg ha.le hx),abs_of_nonneg (mul_nonneg ha.le hy)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    gcongr
  have hs := hanti.summable_of_integrableOn_Ioi_zero hi.integrableOn (fun v _ => hn v)
  have hsum := hanti.tsum_le_integral hi.integrableOn (fun v _ => hn v)
  have htail := hanti.tsum_add_one_le_integral hi.integrableOn (fun v _ => hn v)
  have hm : (∫v in Ioi (0:ℝ),f v)≤M/a := by
    calc
      _ ≤ ∫v : ℝ,f v := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
      _ = (∫v : ℝ,kernel s v)/a := by
        dsimp [f]
        rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [M];linarith [le_abs_self (∫v : ℝ,kernel s v)]) ha.le
  have hnatur : (fun n : ℕ => line s a (n:ℤ))=fun n : ℕ => f n := by
    funext n
    simp only [line,f,kernel,Int.cast_natCast]
  have hneg : (fun n : ℕ => line s a (-(n+1)))=fun n : ℕ => f (n+1:ℕ) := by
    funext n
    simp only [line,f,kernel,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,mul_neg,abs_neg]
  have hs₁ : Summable (fun n : ℕ => line s a (n:ℤ)) := by rw [hnatur];exact hs
  have hs₂ : Summable (fun n : ℕ => line s a (-(n+1))) := by rw [hneg];exact (summable_nat_add_iff 1).mpr hs
  refine ⟨hs₁.of_nat_of_neg_add_one hs₂,?_⟩
  rw [tsum_of_nat_of_neg_add_one hs₁ hs₂,hnatur,hneg]
  have hz : f 0=1 := by simp [f,kernel]
  rw [hz] at hsum
  calc
    _ ≤ (1+M/a)+M/a := add_le_add (hsum.trans (add_le_add_right hm 1)) (htail.trans hm)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,one_mul]
      nlinarith [inv_pos.mpr ha]

/-- Uniform anisotropic lattice mass, paying one scale factor per coordinate. -/
theorem mass_bound (s : ℝ) (hs : 1<s) : ∃C : ℝ,0<C ∧ ∀a : Fin 3 → ℝ,(∀i,0<a i) →
    Summable (weight s a) ∧ (∑'m,weight s a m)≤C*∏i,(1+1/a i) := by
  obtain ⟨C,hC,hb⟩ := line_bound s hs
  refine ⟨C^3,by positivity,?_⟩
  intro a ha
  have hs (i : Fin 3) := (hb (a i) (ha i)).1
  have hs12 := (hs 1).mul_of_nonneg (hs 2) (line_nonneg s _) (line_nonneg s _)
  have hs012 := (hs 0).mul_of_nonneg hs12 (line_nonneg s _) (fun p => mul_nonneg (line_nonneg s _ _) (line_nonneg s _ _))
  let e : (Fin 3 → ℤ) → ℤ × ℤ × ℤ := fun m => (m 0,m 1,m 2)
  have he : Function.Injective e := by
    intro m n h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    funext i
    fin_cases i <;> assumption
  have hw : Summable (weight s a) := by
    change Summable (fun m => weight s a m)
    simpa only [Function.comp_def,e,weight,Fin.prod_univ_three,mul_assoc] using hs012.comp_injective he
  refine ⟨hw,?_⟩
  have hle := hw.tsum_le_tsum_of_inj e he
    (fun p _ => mul_nonneg (line_nonneg s _ _) (mul_nonneg (line_nonneg s _ _) (line_nonneg s _ _)))
    (fun m => by simp only [weight,Fin.prod_univ_three,e];ring_nf;exact le_rfl) hs012
  calc
    _ ≤ ∑'p : ℤ × ℤ × ℤ,line s (a 0) p.1*(line s (a 1) p.2.1*line s (a 2) p.2.2) := hle
    _ = (∑'m,line s (a 0) m)*((∑'m,line s (a 1) m)*(∑'m,line s (a 2) m)) := by
      rw [←(hs 0).tsum_mul_tsum hs12 hs012,←(hs 1).tsum_mul_tsum (hs 2) hs12]
    _ ≤ (C*(1+1/a 0))*((C*(1+1/a 1))*(C*(1+1/a 2))) := by
      have hp (i : Fin 3) : 0≤∑'m,line s (a i) m := tsum_nonneg (line_nonneg s _)
      have hc (i : Fin 3) : 0≤C*(1+1/a i) := by have hai := ha i;positivity
      exact mul_le_mul (hb _ (ha 0)).2
        (mul_le_mul (hb _ (ha 1)).2 (hb _ (ha 2)).2 (hp 2) (hc 1))
        (mul_nonneg (hp 1) (hp 2)) (hc 0)
    _ = _ := by rw [Fin.prod_univ_three];ring

end DirichletWeylBound.AnisotropicLatticePower
