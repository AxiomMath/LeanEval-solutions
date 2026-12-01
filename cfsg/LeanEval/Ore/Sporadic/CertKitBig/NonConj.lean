module

public import LeanEval.Ore.Sporadic.CertKitBig.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# CertKitBig: cheap non-conjugacy certificates

* **orders**: `orderOf g` certified on the base points (`g^o`, `g^(o/p)` evaluated at the base points
  only: elements of `Gp` fixing the base are trivial);
* **label counts**: `#{q | lab q (g^e q) = c}` is a conjugacy invariant when `lab` is `Gp`-invariant.

Both yield "no `y ∈ Gp` with `y g = g2 y`".
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ}

/-- transporters preserve the order -/
theorem order_eq_of_transporter {g g2 y : P n} (hyc : y * g = g2 * y) :
    orderOf g = orderOf g2 := by
  have h2 : g2 = y * g * y⁻¹ := by rw [hyc]; group
  have := orderOf_injective (MulAut.conj y).toMonoidHom (MulAut.conj y).injective g
  rw [h2]
  simpa using this.symm

/-- Elements of different order admit no transporter, so they are not conjugate in any subgroup. -/
theorem no_transporter_of_order_ne {g g2 : P n} (h : orderOf g ≠ orderOf g2) (Gp : Subgroup (P n)) :
    ¬ ∃ y ∈ Gp, y * g = g2 * y := fun ⟨_, _, hyc⟩ => h (order_eq_of_transporter hyc)

/-- the order of `g ∈ Gp` from evaluations on the base points only -/
theorem orderOf_eq_of_base {Gp : Subgroup (P n)} (hbase : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1)
    {g : P n} (hg : g ∈ Gp) {o : ℕ} (ho : 0 < o) (h1 : ∀ j < m, app (g ^ o) j = j)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ o → ∃ j < m, app (g ^ (o / p)) j ≠ j) : orderOf g = o := by
  refine orderOf_eq_of_pow_and_pow_div_prime ho (hbase _ (Gp.pow_mem hg o) h1) ?_
  intro p hp hpo hone
  obtain ⟨j, hj, hne⟩ := h2 p hp hpo
  apply hne
  rw [hone]
  exact app_one j

/-- label counts -/
@[expose] noncomputable def labCount (lab : ℕ → ℕ → ℕ) (n : ℕ) (g : P n) (e c : ℕ) : ℕ :=
  open Classical in ((Finset.range n).filter fun q => lab q (app (g ^ e) q) = c).card

/-- A transporter `y ∈ Gp` between `g` and `g2` preserves the label counts `labCount`. -/
theorem labCount_eq_of_transporter {Gp : Subgroup (P n)} {lab : ℕ → ℕ → ℕ}
    (hlab : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → lab (app σ p) (app σ q) = lab p q)
    {g g2 y : P n} (hy : y ∈ Gp) (hyc : y * g = g2 * y) (e c : ℕ) :
    labCount lab n g2 e c = labCount lab n g e c := by
  classical
  unfold labCount
  have hpow : y * g ^ e = g2 ^ e * y := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← hyc]
  refine Finset.card_bij (fun q _ => app y⁻¹ q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    refine ⟨app_lt _ hq.1, ?_⟩
    have h1 := hlab y hy (app y⁻¹ q) (app (g ^ e) (app y⁻¹ q)) (app_lt _ hq.1)
      (app_lt _ (app_lt _ hq.1))
    have h2 : app y (app (g ^ e) (app y⁻¹ q)) = app (g2 ^ e) q := by
      have := congrArg (fun z => app z (app y⁻¹ q)) hpow
      simp only [app_mul] at this
      rw [this, app_app_inv]
    rw [app_app_inv, h2] at h1
    rw [← h1]; exact hq.2
  · intro a ha b hb h
    have := congrArg (app y) h
    rwa [app_app_inv, app_app_inv] at this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine ⟨app y q, ?_, app_inv_app y q⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨app_lt _ hq.1, ?_⟩
    have h1 := hlab y hy q (app (g ^ e) q) hq.1 (app_lt _ hq.1)
    have h2 : app y (app (g ^ e) q) = app (g2 ^ e) (app y q) := by
      have := congrArg (fun z => app z q) hpow
      simp only [app_mul] at this
      exact this
    rw [h2] at h1
    rw [h1]; exact hq.2

/-- Different label counts exclude a transporter in `Gp`. -/
theorem no_transporter_of_count_ne {Gp : Subgroup (P n)} {lab : ℕ → ℕ → ℕ}
    (hlab : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → lab (app σ p) (app σ q) = lab p q)
    {g g2 : P n} (e c : ℕ) (h : labCount lab n g e c ≠ labCount lab n g2 e c) :
    ¬ ∃ y ∈ Gp, y * g = g2 * y := fun ⟨y, hy, hyc⟩ =>
  h (labCount_eq_of_transporter hlab hy hyc e c).symm

end CFSG.LeanEval.Ore.CertKitBig
