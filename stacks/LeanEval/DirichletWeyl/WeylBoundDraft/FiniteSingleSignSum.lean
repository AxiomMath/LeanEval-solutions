module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePoissonSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SingleSignMask

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteSingleSignSum
open Complex Real
open ZeroDyadicAssembly (Index primal modulus moduli)

/-- Keep exactly one genuine Bessel sign in the original finite Poisson total. -/
def total (q D : ℕ) (S : ℕ → Finset Index)
    (F : ℕ → DyadicSeries.Scale → ℕ → Bool → ℂ) (b : Bool) : ℂ :=
  FinitePoissonSum.total q D S (fun d n r => SingleSignMask.mask b (F d n r))

/-- Exact single-sign coefficient2/d, with all original arithmetic and modulus masks. -/
theorem total_eq (q D : ℕ) (S : ℕ → Finset Index)
    (F : ℕ → DyadicSeries.Scale → ℕ → Bool → ℂ) (b : Bool) :
    total q D S F b = ∑d∈Finset.Icc 1 D,if d.Coprime q then
      (2/(d:ℂ))*∑v∈S d,∑r∈moduli q (modulus v),
        (DyadicPartition.window (((q*r:ℕ):ℝ)/modulus v):ℂ)*F d (primal v) r b else 0 := by
  unfold total FinitePoissonSum.total
  simp only [SingleSignMask.pair]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> ring

/-- One-sign approximation inherits the genuine finite error with every counting factor. -/
theorem norm_total_error_le (q D : ℕ) (S : ℕ → Finset Index)
    (F G : ℕ → DyadicSeries.Scale → ℕ → Bool → ℂ) {E V R : ℝ}
    (hE : 0≤E) (hV : 0≤V) (hR : 0≤R)
    (hS : ∀d∈Finset.Icc 1 D,(S d).card≤V)
    (hmod : ∀d∈Finset.Icc 1 D,∀v∈S d,(moduli q (modulus v)).card≤R)
    (herror : ∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈S d,∀r∈moduli q (modulus v),∀b,
      ‖F d (primal v) r b-G d (primal v) r b‖≤E) (b : Bool) :
    ‖total q D S F b-total q D S G b‖≤4*E*(D:ℝ)*V*R := by
  apply FinitePoissonSum.norm_total_error_le q D S _ _ hE hV hR hS hmod
  intro d hd hc v hv r hr c
  exact SingleSignMask.norm_difference _ _ hE (herror d hd hc v hv r hr) b c

end DirichletWeylBound.FiniteSingleSignSum
