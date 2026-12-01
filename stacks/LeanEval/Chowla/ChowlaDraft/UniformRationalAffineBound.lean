import Mathlib
import LeanEval.Chowla.ChowlaDraft.ProportionalAvoidingPrime
import LeanEval.Chowla.ChowlaDraft.RationalAffineParameters
import LeanEval.Chowla.ChowlaDraft.RationalAffineResidueBound
import LeanEval.Chowla.ChowlaDraft.RationalSeparationProduct
import LeanEval.Chowla.ChowlaDraft.UniformNoncoprimeAffineBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Uniform affine saving for rationally distinct forms

Rationally distinct affine forms admit a uniform power saving at the sharp field-size threshold; the coprime case is the zero common-factor specialization.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Rationally distinct affine forms admit a uniform power saving at the sharp
field-size threshold. The saving precedes every fixed common-factor degree bound. -/
theorem exists_uniform_noncoprime_rational_affine_power_saving_of_affine_bound (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {θ : ℝ} (hθ : 0<θ) (hθq : θ<1/4)
    (haffine : ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ (d : ℕ), d₀≤ d → 0< d → ∀ (B a M : ι → F[X]),
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ (rationalAffineOffsetRatio A H θ)*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ (rationalAffineMultiplierRatio H θ)*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ B a M : ι → F[X],
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hθ1 : θ<1 := by linarith
  have hden : 0<1-θ := sub_pos.mpr hθ1
  obtain ⟨δ,hδ,huniform⟩ := haffine
  let ε := min (δ*(1-θ)) (θ/4)
  have hε : 0<ε := rationalAffine_combined_saving_pos hδ hθ hθ1
  refine ⟨ε,hε,fun J => ?_⟩
  obtain ⟨C,hC,d₁,hCbound⟩ := huniform J
  let s : Finset (ι × ι) := Finset.univ.filter (fun ij => ij.1≠ij.2)
  let K : ℝ := (Fintype.card ι : ℝ)*H+(s.card : ℝ)*(A+H)
  have hK : 0≤ K := by dsimp [K]; positivity
  obtain ⟨d₂,hd₂⟩ := exists_uniform_proportional_monic_irreducible_not_dvd (F := F)
    (show 0≤ K+(J : ℝ) by positivity) hθ
  obtain ⟨d₃,hd₃⟩ := exists_nat_ge (max ((Fintype.card ι : ℝ)/θ) ((d₁ : ℝ)/(1-θ)))
  refine ⟨C+Fintype.card ι,by positivity,max d₂ d₃+1,fun d hd B a M hB hsB hBJ ha hM hcop hda hdM hgap hdistinct => ?_⟩
  have hd0 : 0< d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd0
  have hd1R : (1 : ℝ)≤ d := by exact_mod_cast hd0
  have hd₃R : (d₃ : ℝ)≤ d := by exact_mod_cast (show d₃≤ d by omega)
  have hkθ : (Fintype.card ι : ℝ)≤θ*d := by
    have hh := (le_max_left ((Fintype.card ι : ℝ)/θ) ((d₁ : ℝ)/(1-θ))).trans
      (hd₃.trans hd₃R)
    have hh' := (div_le_iff₀ hθ).mp hh
    nlinarith
  have hd₁R : (d₁ : ℝ)≤(1-θ)*d := by
    have hh := (le_max_right ((Fintype.card ι : ℝ)/θ) ((d₁ : ℝ)/(1-θ))).trans
      (hd₃.trans hd₃R)
    have hh' := (div_le_iff₀ hden).mp hh
    nlinarith
  let Q := rationalSeparationProduct s a M * ∏ i, B i
  have hsep : rationalSeparationProduct s a M≠0 := by
    apply rationalSeparationProduct_ne_zero s a M (fun i => (hM i).ne_zero)
    intro ij hij
    exact hdistinct ij.1 ij.2 (Finset.mem_filter.mp hij).2
  have hBprod : (∏ i, B i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hB i).ne_zero)
  have hQ : Q≠0 := mul_ne_zero hsep hBprod
  have hQdeg : (Q.natDegree : ℝ)≤(K+(J : ℝ))*d := by
    have hsepdeg := natDegree_rationalSeparationProduct_le s a M A H d hda hdM
    have hBdeg : ((∏ i, B i).natDegree : ℝ)≤ J := by
      exact_mod_cast (natDegree_prod_le Finset.univ B).trans hBJ
    have hdeg : (Q.natDegree : ℝ)≤
        (rationalSeparationProduct s a M).natDegree+(∏ i, B i).natDegree := by
      exact_mod_cast natDegree_mul_le (p := rationalSeparationProduct s a M) (q := ∏ i, B i)
    have hJ := mul_le_mul_of_nonneg_left hd1R (Nat.cast_nonneg J : (0 : ℝ)≤ J)
    dsimp only [K] at *
    nlinarith
  obtain ⟨P,hP,hPi,havoid,htlow,hthigh,_⟩ := hd₂ d (by omega) Q hQ hQdeg
  have havoidsep : ¬P∣rationalSeparationProduct s a M :=
    fun h => havoid (dvd_mul_of_dvd_left h _)
  obtain ⟨havoidM,havoiddiff⟩ := rationalSeparationProduct_avoid s a M havoidsep
  have havoidB (i : ι) : ¬P∣B i := by
    intro hi
    exact havoid (dvd_mul_of_dvd_right
      (hi.trans (Finset.dvd_prod_of_mem B (Finset.mem_univ i))) _)
  have hPM (i : ι) : IsCoprime P (M i) := (hPi.isCoprime_or_dvd (M i)).resolve_right (havoidM i)
  have hPB (i : ι) : IsCoprime P (B i) := (hPi.isCoprime_or_dvd (B i)).resolve_right (havoidB i)
  have htd : P.natDegree≤ d := by
    have ht : (P.natDegree : ℝ)≤ d := by nlinarith
    exact_mod_cast ht
  have hn0 : 0< d-P.natDegree := by
    have ht : (P.natDegree : ℝ)< d := by nlinarith
    have htn : P.natDegree< d := by exact_mod_cast ht
    omega
  have hn₁ : d₁≤ d-P.natDegree := by
    have hh : (d₁ : ℝ)≤(d : ℝ)-P.natDegree := by nlinarith
    exact_mod_cast (show (d₁ : ℝ)≤((d-P.natDegree : ℕ) : ℝ) by simpa only [Nat.cast_sub htd] using hh)
  have hq1 : (1 : ℝ)≤ Nat.card F := by
    exact_mod_cast (show 1≤ Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F)).le)
  have hgood (z : degreeLT F P.natDegree)
      (hz : ∀ i, ¬P∣B i*a i+z.val*(B i*M i)) :
      ‖∑' g : {g : F[X] // g.Monic ∧ g.natDegree=d-P.natDegree},
        ∏ i, moebius (B i*a i+(z.val+P*g.val)*(B i*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*((d-P.natDegree : ℕ) : ℝ)) := by
    obtain ⟨e,he,_,_,hrepaired⟩ := exists_monic_prime_residue_repair a M ha hM hP
      (mem_degreeLT.mp z.prop)
    have heθ : (e : ℝ)≤θ*d := (by exact_mod_cast he : (e : ℝ)≤ Fintype.card ι).trans hkθ
    have hte : P.natDegree+e< d := by
      have hh : (P.natDegree : ℝ)+e< d := by nlinarith
      exact_mod_cast hh
    have hen : e< d-P.natDegree := by omega
    have hz' (i : ι) : ¬P∣a i+z.val*M i := by
      intro hi
      apply hz i
      convert dvd_mul_of_dvd_right hi (B i) using 1
      ring
    have hnewcop (i : ι) : IsCoprime (M i*P) (a i+(z.val+P*X^e)*M i) :=
      isCoprime_prime_residue_repair hPi (hcop i) (hz' i) e
    have hnewdegree (i : ι) := rationalAffine_transformed_natDegree_bounds hA hH hθ.le hθ1
      d P.natDegree e (a i).natDegree (M i).natDegree hthigh heθ (hda i) (hdM i)
    have hnewMdegree (i : ι) : (M i*P).natDegree=(M i).natDegree+P.natDegree :=
      natDegree_mul (hM i).ne_zero hP.ne_zero
    have hnewcross (i j : ι) (hij : i≠j) :
        derivativeCrossNumerator (a i+(z.val+P*X^e)*M i) (M i*P)
          (a j+(z.val+P*X^e)*M j) (M j*P)≠0 := by
      apply derivativeCrossNumerator_prime_residue_ne_zero hPi
      · intro hi
        rcases hPi.prime.dvd_mul.mp hi with hi | hi
        · exact havoidM i hi
        · exact havoidM j hi
      · exact havoiddiff (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
    have hbound' := hCbound (d-P.natDegree) hn₁ hn0 B
      (fun i => a i+(z.val+P*X^e)*M i) (fun i => M i*P)
      hB hsB hBJ (fun i => (hrepaired i).1) (fun i => (hM i).mul hP) hnewcop
      (fun i => by rw [(hrepaired i).2]; exact (hnewdegree i).1)
      (fun i => by rw [hnewMdegree]; exact (hnewdegree i).2)
      (fun i => by rw [(hrepaired i).2,hnewMdegree]; exact rationalAffine_transformed_degree_gap (hgap i) hte)
      hnewcross
    rw [tsum_affine_residue_eq_repaired (fun i => B i*a i) (fun i => B i*M i) P z.val hen]
    convert hbound' using 1
    congr 1
    apply tsum_congr
    intro g
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring
  have htotal := norm_tsum_affine_moebius_le_good_residue_bound hP htd
    (fun i => B i*a i) (fun i => B i*M i) (fun i => (hPB i).mul_right (hPM i))
    (show 0≤ C*(Nat.card F : ℝ)^((1-δ)*((d-P.natDegree : ℕ) : ℝ)) by positivity) hgood
  have htotal' : ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
      ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
      (Nat.card F : ℝ)^P.natDegree * (C*(Nat.card F : ℝ)^((1-δ)*((d-P.natDegree : ℕ) : ℝ)))+
        (Fintype.card ι : ℝ)*(Nat.card F : ℝ)^(d-P.natDegree) := by
    convert htotal using 1
    congr 1
    apply tsum_congr
    intro f
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring
  have hg := rationalAffine_residue_count_bound hq1 hC.le hδ.le d P.natDegree htd hthigh
  have hb := rationalAffine_bad_residue_bound hq1
    (show (0 : ℝ)≤(Fintype.card ι : ℝ) from Nat.cast_nonneg _) d P.natDegree htd
    (show θ*(d : ℝ)/4≤ P.natDegree by linarith)
  have heg : (1-δ*(1-θ))*(d : ℝ)≤(1-ε)*d :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) hdR.le
  have heb : (1-θ/4)*(d : ℝ)≤(1-ε)*d :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) 1) hdR.le
  have hg' := hg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 heg) hC.le)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 heb)
    (Nat.cast_nonneg (Fintype.card ι)))
  calc
    _ ≤ _ := htotal'
    _ = (Nat.card F : ℝ)^P.natDegree*C*(Nat.card F : ℝ)^((1-δ)*((d-P.natDegree : ℕ) : ℝ))+
        (Fintype.card ι : ℝ)*(Nat.card F : ℝ)^(d-P.natDegree) := by ring
    _ ≤ C*(Nat.card F : ℝ)^((1-ε)*(d : ℝ))+
        (Fintype.card ι : ℝ)*(Nat.card F : ℝ)^((1-ε)*(d : ℝ)) := add_le_add hg' hb'
    _ = _ := by ring

/-- Numerical decay for the actual transformed affine ratios. -/
theorem exists_uniform_noncoprime_rational_affine_power_saving_of_decay
    {η β C₀ : ℝ} (hC₀ : 0< C₀)
    (hdecay : QuadraticCharacterDecay F η β C₀) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    {θ : ℝ} (hθ : 0<θ) (hθq : θ<1/4)
    (hη : 0<η) (hβ : 0<β) (hβhalf : β<1/2)
    (hsize : η*(Fintype.card ι : ℝ)*
      max (1+2*rationalAffineMultiplierRatio H θ)
        (rationalAffineOffsetRatio A H θ+rationalAffineMultiplierRatio H θ) ≤ 1/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ B a M : ι → F[X],
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨hAr,hHr⟩ := rationalAffine_ratios_nonneg hA hH hθ.le (by linarith)
  exact exists_uniform_noncoprime_rational_affine_power_saving_of_affine_bound A H hA hH hθ hθq
    (exists_uniform_noncoprime_affine_power_saving_sharp_of_decay hC₀ hdecay hp i₀
      (rationalAffineOffsetRatio A H θ) (rationalAffineMultiplierRatio H θ)
      hAr hHr hη hβ hβhalf hsize)

/-- Original rational API at the unchanged strict field threshold. -/
theorem exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ B a M : ι → F[X],
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨θ,hθ,hθq,hthreshold⟩ := exists_rational_affine_parameter_slack A H
    ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1) (Nat.card F) hq
  obtain ⟨hAr,hHr⟩ := rationalAffine_ratios_nonneg hA hH hθ.le (by linarith)
  exact exists_uniform_noncoprime_rational_affine_power_saving_of_affine_bound A H hA hH hθ hθq
    (exists_uniform_noncoprime_affine_power_saving_of_card_gt
      hbound hp i₀ (rationalAffineOffsetRatio A H θ) (rationalAffineMultiplierRatio H θ)
      hAr hHr hthreshold)

/-- Primitive input suffices at the same strict field threshold. -/
theorem exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt_of_primitive
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J : ℕ, ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ B a M : ι → F[X],
      (∀ i, (B i).Monic) → (∀ i, Squarefree (B i)) → (∑ i, (B i).natDegree)≤ J →
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (B i*(a i+f.val*M i))‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨θ,hθ,hθq,hthreshold⟩ := exists_rational_affine_parameter_slack A H
    ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1) (Nat.card F) hq
  obtain ⟨hAr,hHr⟩ := rationalAffine_ratios_nonneg hA hH hθ.le (by linarith)
  exact exists_uniform_noncoprime_rational_affine_power_saving_of_affine_bound A H hA hH hθ hθq
    (exists_uniform_noncoprime_affine_power_saving_of_card_gt_of_primitive
      hA₀ hbound hp i₀ (rationalAffineOffsetRatio A H θ) (rationalAffineMultiplierRatio H θ)
      hAr hHr hthreshold)

/-- Coprime rationally distinct affine forms are the zero common-factor case. -/
theorem exists_uniform_rational_affine_power_saving_of_card_gt
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : ι → F[X],
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨δ,hδ,hsave⟩ :=
    exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt hbound hp i₀ A H hA hH hq
  obtain ⟨C,hC,d₀,hCbound⟩ := hsave 0
  refine ⟨δ,hδ,C,hC,d₀,fun d hd a M ha hM hcop hda hdM hgap hdistinct => ?_⟩
  simpa only [one_mul] using hCbound d hd (fun _ => 1) a M
    (fun _ => monic_one) (fun _ => squarefree_one) (by simp)
    ha hM hcop hda hdM hgap hdistinct

/-- Primitive coprime specialization. -/
theorem exists_uniform_rational_affine_power_saving_of_card_gt_of_primitive
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : ι → F[X],
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ)≤ H*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨δ,hδ,hsave⟩ :=
    exists_uniform_noncoprime_rational_affine_power_saving_of_card_gt_of_primitive hA₀ hbound hp i₀ A H hA hH hq
  obtain ⟨C,hC,d₀,hCbound⟩ := hsave 0
  refine ⟨δ,hδ,C,hC,d₀,fun d hd a M ha hM hcop hda hdM hgap hdistinct => ?_⟩
  simpa only [one_mul] using hCbound d hd (fun _ => 1) a M
    (fun _ => monic_one) (fun _ => squarefree_one) (by simp)
    ha hM hcop hda hdM hgap hdistinct

end ChowlaAndTwinPrimeOverFqT
