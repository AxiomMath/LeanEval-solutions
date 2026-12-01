module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFrequencyPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroDyadicAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePoissonSum
open Complex Real
open ZeroDyadicAssembly (Index primal modulus moduli)

/-- The genuine outer coefficient, character coprimality and smooth modulus weight. -/
def total (q D : ℕ) (S : ℕ → Finset Index)
    (F : ℕ → DyadicSeries.Scale → ℕ → Bool → ℂ) : ℂ :=
  (1/2:ℂ)*∑d∈Finset.Icc 1 D,if d.Coprime q then
    (4/(d:ℂ))*∑v∈S d,∑r∈moduli q (modulus v),
      (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
        (F d (primal v) r false+F d (primal v) r true) else 0

/-- Finite outer summation preserves a uniform error with all counting factors explicit. -/
theorem norm_total_error_le (q D : ℕ) (S : ℕ → Finset Index)
    (F G : ℕ → DyadicSeries.Scale → ℕ → Bool → ℂ) {E V R : ℝ}
    (hE : 0≤E) (hV : 0≤V) (hR : 0≤R)
    (hS : ∀d∈Finset.Icc 1 D,(S d).card≤V)
    (hmod : ∀d∈Finset.Icc 1 D,∀v∈S d,(moduli q (modulus v)).card≤R)
    (herror : ∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈S d,∀r∈moduli q (modulus v),∀b,
      ‖F d (primal v) r b-G d (primal v) r b‖≤E) :
    ‖total q D S F-total q D S G‖≤4*E*(D:ℝ)*V*R := by
  have he : total q D S F-total q D S G=
      (1/2:ℂ)*∑d∈Finset.Icc 1 D,if d.Coprime q then
        (4/(d:ℂ))*∑v∈S d,∑r∈moduli q (modulus v),
          (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
            ((F d (primal v) r false-G d (primal v) r false)+
             (F d (primal v) r true-G d (primal v) r true)) else 0 := by
    simp only [total,← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs
    · simp only [← mul_sub,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro r hr
      ring
    · simp
  rw [he,norm_mul]
  have hhalf : ‖(1/2:ℂ)‖=(1/2:ℝ) := by norm_num
  rw [hhalf]
  have hrow (d : ℕ) (hd : d∈Finset.Icc 1 D) :
      ‖if d.Coprime q then (4/(d:ℂ))*∑v∈S d,∑r∈moduli q (modulus v),
        (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
          ((F d (primal v) r false-G d (primal v) r false)+
           (F d (primal v) r true-G d (primal v) r true)) else 0‖≤8*E*V*R := by
    split_ifs with hc
    · have hd1 : (1:ℝ)≤d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hcoeff : ‖4/(d:ℂ)‖≤4 := by
        rw [norm_div,Complex.norm_natCast]
        norm_num
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      rw [norm_mul]
      have hi : ‖∑v∈S d,∑r∈moduli q (modulus v),
          (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*
            ((F d (primal v) r false-G d (primal v) r false)+
             (F d (primal v) r true-G d (primal v) r true))‖≤V*(R*(2*E)) := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑v∈S d,R*(2*E) := by
            apply Finset.sum_le_sum
            intro v hv
            apply (norm_sum_le _ _).trans
            calc
              _ ≤ ∑r∈moduli q (modulus v),2*E := by
                apply Finset.sum_le_sum
                intro r hr
                rw [norm_mul]
                have hw : ‖(DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)‖≤1 := by
                  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DyadicPartition.window_nonneg _)]
                  exact DyadicPartition.window_le_one _
                calc
                  _ ≤ 1*(E+E) := mul_le_mul hw ((norm_add_le _ _).trans
                    (add_le_add (herror d hd hc v hv r hr false) (herror d hd hc v hv r hr true)))
                    (norm_nonneg _) zero_le_one
                  _ = 2*E := by ring
              _ ≤ R*(2*E) := by
                simpa using mul_le_mul_of_nonneg_right (hmod d hd v hv) (by positivity : 0≤2*E)
          _ ≤ V*(R*(2*E)) := by
            simpa using mul_le_mul_of_nonneg_right (hS d hd) (by positivity : 0≤R*(2*E))
      exact (mul_le_mul hcoeff hi (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · simp only [norm_zero]
      positivity
  calc
    _ ≤ (1/2:ℝ)*∑d∈Finset.Icc 1 D,(8*E*V*R) := by
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hrow)) (by norm_num)
    _ = _ := by simp [Nat.card_Icc];ring

end DirichletWeylBound.FinitePoissonSum
