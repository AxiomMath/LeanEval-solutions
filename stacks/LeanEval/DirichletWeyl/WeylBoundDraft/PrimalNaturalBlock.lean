module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimalBlockSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedNaturalDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimalNaturalBlock
open Complex CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson

/-- Literal plus primal term, including the Kuznetsov 1/c and the actual sqrt-normalized weight. -/
def plusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) : ℂ :=
  weightPlus (r:=r) χ (frequencyVector m)*
    NormalizedDyadicWeight.plus χ T d ((q*r : ℕ):ℝ) n (latticePoint 3 1 m)/((q*r : ℕ):ℂ)

/-- The actual negative Kloosterman argument and all multiplicative character factors are retained. -/
def minusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) : ℂ :=
  weightMinus (r:=r) χ (frequencyVector m)*
    NormalizedDyadicWeight.minus χ T d ((q*r : ℕ):ℝ) n (latticePoint 3 1 m)/((q*r : ℕ):ℂ)

def mass {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) : ℝ :=
  ∑ m∈PrimalBlockSupport.box n, (‖plusTerm (r:=r) χ T d n m‖+‖minusTerm (r:=r) χ T d n m‖)

def block {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) : ℂ :=
  ∑ m∈PrimalBlockSupport.box n, (plusTerm (r:=r) χ T d n m+minusTerm (r:=r) χ T d n m)

lemma mass_nonneg {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) : 0≤mass (r:=r) χ T d n := by
  unfold mass
  positivity

lemma norm_block_le_mass {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) : ‖block (r:=r) χ T d n‖≤mass (r:=r) χ T d n :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_add_le _ _))

lemma block_eq_tsum {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) :
    block (r:=r) χ T d n = ∑' m : Fin 3 → ℤ, (plusTerm (r:=r) χ T d n m+minusTerm (r:=r) χ T d n m) := by
  symm
  apply tsum_eq_sum
  intro m hm
  have hz := PrimalBlockSupport.weights_zero_off_box χ T d ((q*r : ℕ):ℝ) n hm
  simp only [plusTerm,minusTerm,hz.1,hz.2,mul_zero,zero_div,add_zero]

lemma norm_terms_le_weights {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) :
    ‖plusTerm (r:=r) χ T d n m‖+‖minusTerm (r:=r) χ T d n m‖ ≤
      ‖NormalizedDyadicWeight.plus χ T d ((q*r : ℕ):ℝ) n (latticePoint 3 1 m)‖+
      ‖NormalizedDyadicWeight.minus χ T d ((q*r : ℕ):ℝ) n (latticePoint 3 1 m)‖ := by
  have hc : (0:ℝ)<(q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  simp only [plusTerm,minusTerm,norm_div,norm_mul,Complex.norm_natCast]
  apply add_le_add
  · apply (div_le_iff₀ hc).mpr
    exact (mul_le_mul_of_nonneg_right (PrimalBlockSupport.norm_weightPlus_le χ _) (norm_nonneg _)).trans_eq (by ring)
  · apply (div_le_iff₀ hc).mpr
    exact (mul_le_mul_of_nonneg_right (PrimalBlockSupport.norm_weightMinus_le χ _) (norm_nonneg _)).trans_eq (by ring)

/-- An actual finite primal lattice norm sum, with every dyadic and modulus factor explicit. -/
theorem exists_mass_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T d : ℝ)
      (n : DyadicSeries.Scale), 1≤T → 0<d →
      mass (r:=r) χ T d n ≤ C*(DyadicPoisson.scales n 0*DyadicPoisson.scales n 1*DyadicPoisson.scales n 2)*
        T^3*(1+((q*r : ℕ):ℝ))*((q:ℝ)*T)^(2*A)/d^(2*A) := by
  obtain ⟨C,hC,hb⟩ := NormalizedNaturalDecay.exists_pair_d_decay A
  refine ⟨8*C,by positivity,?_⟩
  intro q r _ _ χ T d n hT hd
  have hc : (0:ℝ)<(q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hx (m : Fin 3 → ℤ) (hm : m∈PrimalBlockSupport.box n) : ∀i,1≤latticePoint 3 1 m i := by
    intro i
    simpa only [latticePoint_apply,one_mul] using (PrimalBlockSupport.mem_box.mp hm i).1
  calc
    _ ≤ ∑ _m∈PrimalBlockSupport.box n, C*T^3*(1+((q*r : ℕ):ℝ))*((q:ℝ)*T)^(2*A)/d^(2*A) := by
      apply Finset.sum_le_sum
      intro m hm
      exact (norm_terms_le_weights χ T d n m).trans (hb q χ T d _ n _ hT hd hc (hx m hm))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,PrimalBlockSupport.card_box];ring

end DirichletWeylBound.PrimalNaturalBlock
