import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineCongruenceBoundParameters
import LeanEval.Chowla.ChowlaDraft.FixedOffsetMonicRepair
import LeanEval.Chowla.ChowlaDraft.UniformRationalAffineBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Uniform Möbius bounds for affine congruences with relative offsets

Shows that offsets of bounded relative degree are preserved under the gcd parametrization of affine congruences, and derives uniform Möbius-sum bounds for arbitrary relative offsets (`exists_uniform_relative_offset_affine_bound*`) from the rational-offset bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial Classical ChowlaAndTwinPrimeOverFqT
variable {F : Type*} [Field F]

/-- A relative degree bound requires only a fixed short quotient translation. -/
theorem relativeOffsetRepair_monic_natDegree {a M : F[X]} (hM : M.Monic)
    {J : ℕ} (ha : a.natDegree ≤ M.natDegree+J) :
    (a+X^(J+1)*M).Monic ∧ (a+X^(J+1)*M).natDegree=J+1+M.natDegree := by
  have hm : (X^(J+1)*M).Monic := (monic_X_pow _).mul hM
  have hdeg : (X^(J+1)*M).natDegree=J+1+M.natDegree := by
    rw [natDegree_mul (monic_X_pow _).ne_zero hM.ne_zero,natDegree_X_pow]
  have hlt : a.degree<(X^(J+1)*M).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hdeg]
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show a.natDegree< J+1+M.natDegree by omega)
  exact ⟨hm.add_of_right hlt,(natDegree_add_eq_right_of_degree_lt hlt).trans hdeg⟩

/-- A common quotient translation preserves each normalized common factor. -/
theorem gcd_relativeOffsetRepair (a M S : F[X]) : gcd (a+S*M) M = gcd a M := by
  apply gcd_eq_of_dvd_sub_left
  convert dvd_mul_of_dvd_right (dvd_refl M) S using 1
  ring

/-- Both offsets in the gcd congruence parametrization have bounded relative degree. -/
theorem affine_congruence_relative_offset_bounds {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : L.degree < (B / gcd C B).degree) :
    L.natDegree ≤ (B / gcd C B).natDegree+h.natDegree ∧
      ((C*L-h) / B).natDegree ≤ (C / gcd C B).natDegree+h.natDegree := by
  have hLd := natDegree_le_natDegree hL.le
  have hA := natDegree_affine_congruence_offset_le (C := C) (h := h) (L := L) hB
  obtain ⟨_,_,_,_,_,_,hCd,hBd⟩ := monic_primitive_affine_gcd_properties hC hB
  omega

variable {ι : Type*} [Fintype F] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fintype F] in
/-- Uniform cancellation for arbitrary offsets of bounded relative degree. The
saving precedes the fixed relative-degree and common-factor cost. -/
theorem exists_uniform_relative_offset_affine_bound_of_rational_bound (H : ℝ)
    (hrational : ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ B a M : ι → F[X],
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤(H+1/2)*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ K : ℝ, 0< K ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : ι → F[X],
      (∀ i, (M i).Monic) →
      (∀ i, (a i).natDegree ≤ (M i).natDegree+J) →
      (∑ i, (gcd (a i) (M i)).natDegree)≤ J →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤ K*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨δ,hδ,hu⟩ := hrational
  refine ⟨δ,hδ,fun J => ?_⟩
  obtain ⟨K,hK,d₁,hd₁⟩ := hu J
  refine ⟨K,hK,max d₁ (2*(J+1)),fun d hd a M hM ha hcost hratio hdistinct => ?_⟩
  have hNd : J+1< d := by omega
  have hsmall : ((J+1 : ℕ) : ℝ) ≤ (d : ℝ)/2 := by
    have hh : 2*(J+1)≤ d := by omega
    have hhR : (2 : ℝ)*((J+1 : ℕ) : ℝ)≤ d := by exact_mod_cast hh
    linarith
  let a₁ : ι → F[X] := fun i => a i+X^(J+1)*M i
  have ha₁ (i : ι) := relativeOffsetRepair_monic_natDegree (hM i) (ha i)
  have hgcd (i : ι) : gcd (a₁ i) (M i)=gcd (a i) (M i) := gcd_relativeOffsetRepair _ _ _
  have hcost₁ : (∑ i, (gcd (a₁ i) (M i)).natDegree)≤ J := by simpa only [hgcd] using hcost
  have hdistinct₁ : ∀ i j, i≠j → a₁ i*M j-a₁ j*M i≠0 := by
    intro i j hij
    simpa only [a₁,fixedOffsetRepair_cross] using hdistinct i j hij
  rw [tsum_affine_family_fixedOffsetRepair a M
    (fun v => ∏ i, moebius (v i)) hNd]
  change ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
    ∏ i, moebius (a₁ i+f.val*M i)‖ ≤ _
  obtain ⟨D,a₀,M₀,hprop⟩ := exists_monic_primitive_affine_family a₁ M
    (fun i => (ha₁ i).1) hM
  have hae : ∀ i, a₁ i=D i*a₀ i := fun i => (hprop i).2.2.2.2.2.1
  have hMe : ∀ i, M i=D i*M₀ i := fun i => (hprop i).2.2.2.2.2.2.1
  have hdegrees i := (hprop i).2.2.2.2.2.2.2
  have hDcost : (∑ i, (D i).natDegree)≤ J := by
    have heD : D = fun i => gcd (a₁ i) (M i) := funext (fun i => (hprop i).1)
    rw [heD]
    exact hcost₁
  rw [tsum_moebius_eq_primitive_affine D a₁ M a₀ M₀ hae hMe d]
  by_cases hs : ∀ i, Squarefree (D i)
  · apply hd₁ d (by omega) D a₀ M₀ (fun i => (hprop i).2.1) hs hDcost
      (fun i => (hprop i).2.2.1) (fun i => (hprop i).2.2.2.1)
      (fun i => (hprop i).2.2.2.2.1)
    · intro i
      have hbase : ((a₁ i).natDegree : ℝ) ≤ (H+1/2)*d := by
        change ((a i+X^(J+1)*M i).natDegree : ℝ) ≤ _
        rw [(ha₁ i).2, Nat.cast_add]
        nlinarith [hratio i]
      exact (Nat.cast_le.mpr (primitive_affine_natDegree_le
        (hdegrees i).1 (hdegrees i).2).1).trans hbase
    · intro i
      exact (Nat.cast_le.mpr (primitive_affine_natDegree_le
        (hdegrees i).1 (hdegrees i).2).2).trans (hratio i)
    · intro i
      apply (primitive_affine_degree_gap_iff (hdegrees i).1 (hdegrees i).2 d).mpr
      change (a i+X^(J+1)*M i).natDegree≠d+(M i).natDegree
      rw [(ha₁ i).2]
      omega
    · exact primitive_affine_rational_distinct D a₁ M a₀ M₀ hae hMe hdistinct₁
  · rw [tsum_moebius_primitive_affine_eq_zero D a₀ M₀ (not_forall.mp hs) d, norm_zero]
    positivity

/-- Original relative-offset API. -/
theorem exists_uniform_relative_offset_affine_bound
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) (i₀ : ι)
    (H : ℝ) (hH : 0 ≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*(1+2*H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ K : ℝ, 0< K ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : ι → F[X],
      (∀ i, (M i).Monic) →
      (∀ i, (a i).natDegree ≤ (M i).natDegree+J) →
      (∑ i, (gcd (a i) (M i)).natDegree)≤ J →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤ K*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hmax : max (1+2*H) ((H+1/2)+H) = 1+2*H := max_eq_left (by linarith)
  have hq' : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*
      max (1+2*H) ((H+1/2)+H))^2 < Nat.card F := by simpa only [hmax] using hq
  exact exists_uniform_relative_offset_affine_bound_of_rational_bound H
    (exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt
      hbound hp i₀ (H+1/2) H (by linarith) hH hq')

/-- Primitive relative-offset API; saving still precedes J. -/
theorem exists_uniform_relative_offset_affine_bound_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p) (i₀ : ι)
    (H : ℝ) (hH : 0 ≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*(1+2*H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ K : ℝ, 0< K ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : ι → F[X],
      (∀ i, (M i).Monic) →
      (∀ i, (a i).natDegree ≤ (M i).natDegree+J) →
      (∑ i, (gcd (a i) (M i)).natDegree)≤ J →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤ K*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hmax : max (1+2*H) ((H+1/2)+H) = 1+2*H := max_eq_left (by linarith)
  have hq' : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*
      max (1+2*H) ((H+1/2)+H))^2 < Nat.card F := by simpa only [hmax] using hq
  exact exists_uniform_relative_offset_affine_bound_of_rational_bound H
    (exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt_of_primitive
      hA₀ hbound hp i₀ (H+1/2) H (by linarith) hH hq')

/-- The precise relative-offset saving, uniform in the number of affine forms. -/
def RelativeOffsetAffineBound (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (k : ℕ) (_i₀ : Fin k) (H : ℝ), 0≤ H →
    ((p : ℝ)*(Fintype.card (Fin k) : ℝ)*Real.exp 1*(1+2*H))^2< Nat.card F →
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ K : ℝ, 0< K ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : Fin k → F[X],
      (∀ i, (M i).Monic) →
      (∀ i, (a i).natDegree ≤ (M i).natDegree+J) →
      (∑ i, (gcd (a i) (M i)).natDegree)≤ J →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤ K*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))

omit [Fact (Nat.Prime p)] [CharP F p] in
/-- The single and paired Möbius sums in an affine congruence both admit a
uniform saving. The saving is chosen before the nonzero fixed shift. -/
theorem exists_uniform_affine_congruence_moebius_bounds_of_relative_offset_bound
    (hbound : RelativeOffsetAffineBound F p)
    {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(3+α)/(1-α))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C B : F[X], C.Monic → B.Monic →
      ((C.natDegree : ℝ)≤α*n) → 2*B.natDegree≤ n+C.natDegree →
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) ∧
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val*moebius ((C*f.val-h) / B) else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) := by
  let H : ℝ := (1+α)/(1-α)
  let ρ : ℝ := (1-α)/2
  have hρ : 0<ρ := by dsimp [ρ]; linarith
  have hH : 0≤ H := div_nonneg (by linarith) (by linarith)
  have hq2 : ((p : ℝ)*(Fintype.card (Fin 2) : ℝ)*Real.exp 1*(1+2*H))^2 < Nat.card F := by
    convert hq using 1
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    dsimp [H]
    rw [affine_congruence_sharp_ratio_identity (ne_of_lt hα1)]
    ring
  have hq1 : ((p : ℝ)*(Fintype.card (Fin 1) : ℝ)*Real.exp 1*(1+2*H))^2 < Nat.card F := by
    apply lt_of_le_of_lt _ hq2
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, mul_one]
    nlinarith [sq_nonneg ((p : ℝ)*Real.exp 1*(1+2*H))]
  obtain ⟨δ₁,hδ₁,hu₁⟩ := hbound 1 0 H hH hq1
  obtain ⟨δ₂,hδ₂,hu₂⟩ := hbound 2 0 H hH hq2
  let ε := min δ₁ δ₂*ρ
  have hε : 0<ε := mul_pos (lt_min hδ₁ hδ₂) hρ
  have hε₁ : ε≤δ₁*ρ := mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le
  have hε₂ : ε≤δ₂*ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
  refine ⟨ε,hε,fun h hh => ?_⟩
  obtain ⟨K₁,hK₁,d₁,hd₁⟩ := hu₁ h.natDegree
  obtain ⟨K₂,hK₂,d₂,hd₂⟩ := hu₂ h.natDegree
  obtain ⟨n₁,hn₁⟩ := exists_nat_ge ((max d₁ d₂ : ℕ) / ρ : ℝ)
  let q : ℝ := Nat.card F
  have hq0 : 0< q := by dsimp [q]; exact_mod_cast (Nat.card_pos (α := F))
  have hqgt : 1< q := by
    dsimp [q]
    exact_mod_cast (show 1< Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  refine ⟨(K₁+K₂)*q^h.natDegree,by positivity,max n₁ 1,?_⟩
  intro n hn C B hC hB hCn hBn
  have hnR : (n₁ : ℝ)≤ n := by exact_mod_cast (show n₁≤ n by omega)
  have hdmin : (max d₁ d₂ : ℕ) ≤ (ρ*(n : ℝ) : ℝ) := by
    have ht := (div_le_iff₀ hρ).mp (hn₁.trans hnR)
    nlinarith
  by_cases hDh : gcd C B ∣ h
  · obtain ⟨hD,hC₀,hB₀,hcop,hCe,hBe,hCd,hBd⟩ := monic_primitive_affine_gcd_properties hC hB
    have htb : (gcd C B).natDegree≤ B.natDegree := by omega
    have htc : (gcd C B).natDegree≤ C.natDegree := by omega
    have hBdeg : (B / gcd C B).natDegree=B.natDegree-(gcd C B).natDegree := by omega
    have hCdeg : (C / gcd C B).natDegree=C.natDegree-(gcd C B).natDegree := by omega
    have hparams := affine_congruence_sharp_degree_parameters hα hα1 htb htc hCn hBn
    rw [← hBdeg,← hCdeg] at hparams
    obtain ⟨hbn,hnB,hlen,hBratio,hCratio⟩ := hparams
    have hd0 : max d₁ d₂≤ n-(B / gcd C B).natDegree := by
      exact_mod_cast hdmin.trans hlen
    have htd : (gcd C B).natDegree≤ h.natDegree := natDegree_le_of_dvd hDh hh
    obtain ⟨L,hLdeg,hL,hiff,_⟩ := exists_affine_congruence_gcd_remainder hC hB hDh
    let A := (C*L-h) / B
    let B₀ := B / gcd C B
    let C₀ := C / gcd C B
    have hrel := affine_congruence_relative_offset_bounds (h := h) hC hB hLdeg
    have hcost := affine_congruence_common_factor_degree_bound hC hB hh hL
    have hcost₁ : (gcd L B₀).natDegree≤ h.natDegree := by dsimp [B₀]; omega
    have hcost₂ : (gcd L B₀).natDegree+(gcd A C₀).natDegree≤ h.natDegree := by
      dsimp [B₀,A,C₀]
      omega
    have hsingle : ‖∑' g : {g : F[X] // g.Monic ∧ g.natDegree=n-B₀.natDegree},
        moebius (L+B₀*g.val)‖ ≤ K₁*q^((1-δ₁)*((n-B₀.natDegree : ℕ) : ℝ)) := by
      have hu := hd₁ (n-B₀.natDegree) ((le_max_left _ _).trans hd0)
        (fun _ : Fin 1 => L) (fun _ : Fin 1 => B₀) (fun _ => hB₀)
        (fun _ => hrel.1) (by simpa only [Fin.sum_univ_one] using hcost₁)
        (fun _ => hBratio) (by intro i j hij; exact False.elim (hij (Subsingleton.elim _ _)))
      simpa only [Fin.prod_univ_one,mul_comm] using hu
    let a₂ : Fin 2 → F[X] := ![L,A]
    let M₂ : Fin 2 → F[X] := ![B₀,C₀]
    have hpair : ‖∑' g : {g : F[X] // g.Monic ∧ g.natDegree=n-B₀.natDegree},
        moebius (L+B₀*g.val)*moebius (A+C₀*g.val)‖ ≤
        K₂*q^((1-δ₂)*((n-B₀.natDegree : ℕ) : ℝ)) := by
      have hu := hd₂ (n-B₀.natDegree) ((le_max_right _ _).trans hd0) a₂ M₂
        (by intro i; fin_cases i; exact hB₀; exact hC₀)
        (by intro i; fin_cases i; exact hrel.1; exact hrel.2)
        (by simpa [a₂,M₂,Fin.sum_univ_two] using hcost₂)
        (by intro i; fin_cases i; exact hBratio; exact hCratio)
        (by
          intro i j hij
          have hcross := affine_congruence_cross_difference_ne_zero hC hB hh hL
          have hcross' : A*B₀-L*C₀≠0 := hcross
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · change L*C₀-A*B₀≠0
            exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hcross'))
          · exact hcross'
          · exact (hij rfl).elim)
      simpa only [a₂,M₂,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_comm] using hu
    have hlen' : ρ*(n : ℝ)≤((n-(B.natDegree-(gcd C B).natDegree) : ℕ) : ℝ) := by
      simpa only [hBdeg] using hlen
    have htrans₁ := affine_congruence_exponential_transport hqgt hδ₁ hε₁ hK₁.le hbn htb htd hlen'
    have htrans₂ := affine_congruence_exponential_transport hqgt hδ₂ hε₂ hK₂.le hbn htb htd hlen'
    rw [← hBdeg] at htrans₁ htrans₂
    have hKle₁ : K₁*q^h.natDegree≤(K₁+K₂)*q^h.natDegree :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0.le _)
    have hKle₂ : K₂*q^h.natDegree≤(K₁+K₂)*q^h.natDegree :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0.le _)
    constructor
    · rw [tsum_affine_congruence_weight_eq_quotient hC hB hLdeg hL hiff hnB
        (fun f _ => moebius f)]
      apply hsingle.trans
      apply htrans₁.trans
      exact mul_le_mul_of_nonneg_right hKle₁ (Real.rpow_nonneg hq0.le _)
    · rw [tsum_affine_congruence_weight_eq_quotient hC hB hLdeg hL hiff hnB
        (fun f g => moebius f*moebius g)]
      apply hpair.trans
      apply htrans₂.trans
      exact mul_le_mul_of_nonneg_right hKle₂ (Real.rpow_nonneg hq0.le _)
  · have hnone := affine_congruence_no_solution hDh
    simp only [hnone,ite_false,tsum_zero,norm_zero]
    constructor <;> positivity

/-- Original congruence API. -/
theorem exists_uniform_affine_congruence_moebius_bounds
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p)
    {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(3+α)/(1-α))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C B : F[X], C.Monic → B.Monic →
      ((C.natDegree : ℝ)≤α*n) → 2*B.natDegree≤ n+C.natDegree →
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) ∧
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val*moebius ((C*f.val-h) / B) else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) := by
  exact exists_uniform_affine_congruence_moebius_bounds_of_relative_offset_bound
    (fun k i₀ H hH hfield => exists_uniform_relative_offset_affine_bound
      (ι := Fin k) hbound hp i₀ H hH hfield) hα hα1 hq

/-- Primitive congruence API with saving before h. -/
theorem exists_uniform_affine_congruence_moebius_bounds_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p)
    {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(3+α)/(1-α))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C B : F[X], C.Monic → B.Monic →
      ((C.natDegree : ℝ)≤α*n) → 2*B.natDegree≤ n+C.natDegree →
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) ∧
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val*moebius ((C*f.val-h) / B) else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) := by
  exact exists_uniform_affine_congruence_moebius_bounds_of_relative_offset_bound
    (fun k i₀ H hH hfield => exists_uniform_relative_offset_affine_bound_of_primitive
      (ι := Fin k) hA₀ hbound hp i₀ H hH hfield) hα hα1 hq

end ChowlaAndTwinPrimeOverFqT
