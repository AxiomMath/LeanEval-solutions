module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedNaturalDecay
open Complex CoupledPoissonWeight UncutPrimalTerms PrimalPositiveLattice

/-- Extra natural-y powers reserved for a genuine rejected-window saving. -/
def extra (A q : ℕ) (T d : ℝ) (n : Fin 3 → ℕ+) : ℝ :=
  (1+firstVariable q (point n)/T)^A*(1+secondVariable q d (point n)/T^2)^A

lemma extra_pos (A : ℕ) {q : ℕ} [NeZero q] {T d : ℝ} (hT : 0<T) (hd : 0<d)
    (n : Fin 3 → ℕ+) : 0<extra A q T d n := by
  have hn : point n∈positive := fun i => zero_lt_one.trans_le (point_one_le n i)
  have hy₁ := firstVariable_pos (q:=q) hn
  have hy₂ := secondVariable_pos (q:=q) hd hn
  unfold extra
  positivity

/-- Actual uncut spatial kernels have fourth powers of each separate primal denominator. -/
theorem exists_spatial_decay (A : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : Fin 3 → ℕ+),
    1≤T → 0<d → 0<c →
    (‖plus χ T d c n‖+‖minus χ T d c n‖)*extra A q T d n≤
      C*T^3*(1+c)*((q:ℝ)*T)^12/
        (d^8*(point n 0)^4*(point n 1)^4*(point n 2)^4) := by
  obtain ⟨C,hC,hb⟩ := NaturalKernelDecay.exists_pair_decay (A+4)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT0 : 0<T := by linarith
  have hn : point n∈positive := fun i => zero_lt_one.trans_le (point_one_le n i)
  have hy₁ := firstVariable_pos (q:=q) hn
  have hy₂ := secondVariable_pos (q:=q) hd hn
  have hx := besselArgument_pos hc hn
  have hp : 1≤point n 0*point n 1*point n 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (point_one_le n 0) (point_one_le n 1)) (point_one_le n 2)
  have hs : 1≤Real.sqrt (point n 0*point n 1*point n 2) := Real.one_le_sqrt.mpr hp
  have hinv : 1/besselArgument c (point n)≤c := by
    apply (div_le_iff₀ hx).mpr
    unfold besselArgument
    rw [mul_div_cancel₀ _ hc.ne']
    nlinarith [Real.pi_gt_three]
  have he := extra_pos (q:=q) A hT0 hd n
  calc
    _ ≤ (‖CoupledPlusInterior.transform χ T (firstVariable q (point n))
        (secondVariable q d (point n)) (besselArgument c (point n))‖+
      ‖CoupledMinusDecay.transform χ T (firstVariable q (point n))
        (secondVariable q d (point n)) (besselArgument c (point n))‖)*extra A q T d n :=
      mul_le_mul_of_nonneg_right (norm_spatial_pair_le χ T d c n) he.le
    _ ≤ (C*T^3*(1+1/besselArgument c (point n))/
      ((1+firstVariable q (point n)/T)^(A+4)*(1+secondVariable q d (point n)/T^2)^(A+4)))*
        extra A q T d n := mul_le_mul_of_nonneg_right (hb q χ T _ _ _ hT hy₁ hy₂ hx) he.le
    _ = C*T^3*(1+1/besselArgument c (point n))/
      ((1+firstVariable q (point n)/T)^4*(1+secondVariable q d (point n)/T^2)^4) := by
      have heq : (1+firstVariable q (point n)/T)^(A+4)*(1+secondVariable q d (point n)/T^2)^(A+4)=
          ((1+firstVariable q (point n)/T)^4*(1+secondVariable q d (point n)/T^2)^4)*extra A q T d n := by
        simp only [pow_add,extra]
        ring
      rw [heq]
      field_simp
    _ ≤ C*T^3*(1+c)/(d^2*(point n 0*point n 1*point n 2)/((q:ℝ)*T)^3)^4 := by
      apply div_le_div₀ (by positivity) _ (by positivity) (UncutPrimalDecay.natural_denominator hT0 hd n)
      gcongr
    _ = _ := by field_simp

/-- One uniform squared product p-series majorant for both original signs and all four variables. -/
theorem exists_squared_weight (A L : ℕ) : ∃D : ℝ,0<D ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤q → 1≤T → T≤q → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀v : Index,
    (‖term (r:=r) χ T false v‖+‖term (r:=r) χ T true v‖)*extra A q T v.1 v.2≤
      D*(q:ℝ)^(L+27)*weight v^2 := by
  obtain ⟨C,hC,hb⟩ := exists_spatial_decay A
  refine ⟨4*C,by positivity,?_⟩
  intro q r _ _ χ T hq hT hTq hcq v
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by linarith
  have hT0 : 0<T := by linarith
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hd : (1:ℝ)≤v.1 := by exact_mod_cast v.1.property
  have hd0 : (0:ℝ)<v.1 := by positivity
  have hn : ∀i,0<point v.2 i := fun i => zero_lt_one.trans_le (point_one_le v.2 i)
  have hn0 := hn 0
  have hn1 := hn 1
  have hn2 := hn 2
  have hc' : 1+((q*r:ℕ):ℝ)≤2*(q:ℝ)^L := by have := one_le_pow₀ hq1 (n:=L);linarith
  have hd4 : (v.1:ℝ)^4≤(v.1:ℝ)^8 := pow_le_pow_right₀ hd (by norm_num)
  have hden : (v.1:ℝ)^4*(point v.2 0)^4*(point v.2 1)^4*(point v.2 2)^4≤
      (v.1:ℝ)^8*(point v.2 0)^4*(point v.2 1)^4*(point v.2 2)^4 := by gcongr
  have he := extra_pos (q:=q) A hT0 hd0 v.2
  calc
    _ ≤ (2*(‖plus χ T v.1 ((q*r:ℕ):ℝ) v.2‖+‖minus χ T v.1 ((q*r:ℕ):ℝ) v.2‖))*extra A q T v.1 v.2 :=
      mul_le_mul_of_nonneg_right (norm_term_pair_le χ T v) he.le
    _ = 2*((‖plus χ T v.1 ((q*r:ℕ):ℝ) v.2‖+‖minus χ T v.1 ((q*r:ℕ):ℝ) v.2‖)*extra A q T v.1 v.2) := by ring
    _ ≤ 2*(C*T^3*(1+((q*r:ℕ):ℝ))*((q:ℝ)*T)^12/
        ((v.1:ℝ)^8*(point v.2 0)^4*(point v.2 1)^4*(point v.2 2)^4)) := by
      exact mul_le_mul_of_nonneg_left (hb q χ T v.1 _ v.2 hT hd0 hc) (by norm_num)
    _ ≤ 2*(C*(q:ℝ)^3*(2*(q:ℝ)^L)*((q:ℝ)*(q:ℝ))^12/
        ((v.1:ℝ)^4*(point v.2 0)^4*(point v.2 1)^4*(point v.2 2)^4)) := by
      gcongr
    _ = _ := by
      simp only [weight,coordinate,Fin.prod_univ_three,point,pow_add]
      field_simp
      ring

end DirichletWeylBound.WeightedNaturalDecay
