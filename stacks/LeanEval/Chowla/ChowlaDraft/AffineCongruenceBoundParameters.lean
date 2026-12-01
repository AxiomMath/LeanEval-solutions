import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineCongruenceGCD

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Parameter bookkeeping for affine congruence bounds

Elementary real-parameter lemmas (sharp degree/ratio identities, exponential transport of savings) and an indicator-sum reparametrization used to turn a bound on solutions of affine congruences `C*f ≡ h (mod B)` into a power-saving bound in the original degree.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial Classical ChowlaAndTwinPrimeOverFqT

/-- The divisor-size constraints give the sharp quotient-length and multiplier ratios. -/
theorem affine_congruence_sharp_degree_parameters {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    {n b c t : ℕ} (htb : t≤ b) (htc : t≤ c)
    (hc : (c : ℝ)≤α*n) (hb : 2*b≤ n+c) :
    b≤ n ∧ b-t≤ n ∧
      (1-α)/2*(n : ℝ) ≤ ((n-(b-t) : ℕ) : ℝ) ∧
      ((b-t : ℕ) : ℝ) ≤ (1+α)/(1-α)*((n-(b-t) : ℕ) : ℝ) ∧
      ((c-t : ℕ) : ℝ) ≤ (1+α)/(1-α)*((n-(b-t) : ℕ) : ℝ) := by
  have hn : (0 : ℝ)≤ n := Nat.cast_nonneg n
  have ht : (0 : ℝ)≤ t := Nat.cast_nonneg t
  have hbR : (2 : ℝ)*b≤ n+c := by exact_mod_cast hb
  have hbnR : (b : ℝ)≤ n := by nlinarith [mul_nonneg (sub_pos.mpr hα1).le hn]
  have hbn : b≤ n := by exact_mod_cast hbnR
  have hbtn : b-t≤ n := (Nat.sub_le _ _).trans hbn
  have hlen : (1-α)/2*(n : ℝ)≤((n-(b-t) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbtn, Nat.cast_sub htb]
    nlinarith
  have hden : 1-α≠0 := ne_of_gt (sub_pos.mpr hα1)
  have hH : 0≤(1+α)/(1-α) := div_nonneg (by linarith) (by linarith)
  have hscale : (1+α)/2*(n : ℝ)≤(1+α)/(1-α)*((n-(b-t) : ℕ) : ℝ) := by
    calc
      _ = (1+α)/(1-α)*((1-α)/2*(n : ℝ)) := by field_simp [hden]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlen hH
  refine ⟨hbn,hbtn,hlen,?_,?_⟩
  · apply le_trans _ hscale
    rw [Nat.cast_sub htb]
    nlinarith
  · apply le_trans _ hscale
    rw [Nat.cast_sub htc]
    nlinarith [mul_nonneg (sub_pos.mpr hα1).le hn]

/-- The sharp multiplier ratio has precisely the field-size factor in the local theorem. -/
theorem affine_congruence_sharp_ratio_identity {α : ℝ} (hα : α≠1) :
    1+2*((1+α)/(1-α))=(3+α)/(1-α) := by
  have hden : 1-α≠0 := sub_ne_zero.mpr (Ne.symm hα)
  field_simp
  ring

/-- A positive relative saving in quotient length gives a positive saving in the original degree. -/
theorem affine_congruence_saving_pos {α δ : ℝ} (hα : α<1) (hδ : 0<δ) :
    0<δ*((1-α)/2) := mul_pos hδ (by linarith)

/-- The fixed gcd degree is the only exponential loss when transporting the saving. -/
theorem affine_congruence_exponential_transport {q δ ε ρ K : ℝ}
    (hq : 1< q) (hδ : 0<δ) (hε : ε≤δ*ρ) (hK : 0≤ K)
    {n b t J : ℕ} (hbn : b≤ n) (htb : t≤ b) (htJ : t≤ J)
    (hlen : ρ*(n : ℝ)≤((n-(b-t) : ℕ) : ℝ)) :
    K*q^((1-δ)*((n-(b-t) : ℕ) : ℝ)) ≤
      (K*q^J)*q^((n : ℝ)-(b : ℝ)-ε*n) := by
  have hbtn : b-t≤ n := (Nat.sub_le _ _).trans hbn
  have hlen_eq : ((n-(b-t) : ℕ) : ℝ)=(n : ℝ)-b+t := by
    rw [Nat.cast_sub hbtn,Nat.cast_sub htb]
    ring
  have hexp : (1-δ)*((n-(b-t) : ℕ) : ℝ)≤(J : ℝ)+((n : ℝ)-b-ε*n) := by
    have hJ : (t : ℝ)≤ J := by exact_mod_cast htJ
    have hs := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
    have hl := mul_le_mul_of_nonneg_left hlen hδ.le
    rw [hlen_eq] at hl ⊢
    nlinarith
  calc
    _ ≤ K*q^((J : ℝ)+((n : ℝ)-b-ε*n)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le hexp) hK
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans hq),Real.rpow_natCast]; ring

variable {F : Type*} [Field F] [Fintype F]

private theorem tsum_ite_eq_predicate_int {ι : Type*} [Finite ι] (p : ι → Prop) (w : ι → ℤ) :
    (∑' i, if p i then w i else 0) = ∑' i : {i // p i}, w i.val := by
  let := Fintype.ofFinite ι
  simp only [tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by simp) w

/-- Exact indicator-sum parametrization simultaneously tracks a solution and its quotient. -/
theorem tsum_affine_congruence_weight_eq_quotient {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hLdeg : L.degree < (B / gcd C B).degree)
    (hL : B ∣ C*L-h) (hcong : ∀ f : F[X], B ∣ C*f-h ↔ f %ₘ (B / gcd C B)=L)
    {n : ℕ} (hn : (B / gcd C B).natDegree≤ n) (w : F[X] → F[X] → ℤ) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
      if B ∣ C*f.val-h then w f.val ((C*f.val-h) / B) else 0) =
    ∑' g : {g : F[X] // g.Monic ∧ g.natDegree=n-(B / gcd C B).natDegree},
      w (L+(B / gcd C B)*g.val) ((C*L-h) / B+(C / gcd C B)*g.val) := by
  let e : {f : {f : F[X] // f.Monic ∧ f.natDegree=n} // B ∣ C*f.val-h} ≃
      {f : F[X] // f.Monic ∧ f.natDegree=n ∧ B ∣ C*f-h} := {
    toFun := fun f => ⟨f.val.val,f.val.prop.1,f.val.prop.2,f.prop⟩
    invFun := fun f => ⟨⟨f.val,f.prop.1,f.prop.2.1⟩,f.prop.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hB₀ := (monic_primitive_affine_gcd_properties hC hB).2.2.1
  calc
    _ = ∑' f : {f : {f : F[X] // f.Monic ∧ f.natDegree=n} // B ∣ C*f.val-h},
        w f.val.val ((C*f.val.val-h) / B) :=
      tsum_ite_eq_predicate_int _ _
    _ = ∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n ∧ B ∣ C*f-h},
        w f.val ((C*f.val-h) / B) :=
      e.tsum_eq (fun f => w f.val ((C*f.val-h) / B))
    _ = _ := by
      have he := (monicAffineCongruenceEquiv hB₀ hLdeg hcong hn).symm.tsum_eq
        (fun f : {f : F[X] // f.Monic ∧ f.natDegree=n ∧ B ∣ C*f-h} =>
          w f.val ((C*f.val-h) / B))
      simpa only [monicAffineCongruenceEquiv_symm_apply,
        affine_congruence_quotient_identity hC hB hL] using he.symm

end ChowlaAndTwinPrimeOverFqT
