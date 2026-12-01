import Mathlib
import LeanEval.Chowla.ChowlaDraft.NormResultant
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionDivisorSplit
import LeanEval.Chowla.ChowlaDraft.ReciprocalFourier

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Fourier analysis for prime progressions

Expresses factorization counts in progressions as indicators of cosets of a low-degree subgroup of `F[X]/M`, and bounds weighted coset sums by Fourier coefficients.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

/-- A normalized Fourier average loses no factor when every additive-character
sum has the same bound, including the trivial character. -/
theorem weighted_coset_fourier_norm_le {G α : Type*} [AddCommGroup G] [Fintype G]
    [Fintype α] (H : AddSubgroup G) (x : α → G) (w : α → ℂ) (b : G) {C : ℝ}
    (hbound : ∀ ψ : AddChar G ℂ, ‖∑ a : α, w a*ψ (x a)‖≤ C) :
    ‖∑ a : α, if x a-b∈H then w a else 0‖≤ C := by
  rw [weighted_coset_fourier H x w b,norm_mul,norm_inv,Complex.norm_natCast]
  have hsum : ‖∑ ψ : AddChar (G ⧸ H) ℂ,
      ψ (-(QuotientAddGroup.mk b : G ⧸ H))*
        ∑ a : α, w a*ψ (QuotientAddGroup.mk (x a))‖ ≤ (Fintype.card (G ⧸ H) : ℝ)*C := by
    calc
      _ ≤ ∑ _ψ : AddChar (G ⧸ H) ℂ, C := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro ψ hψ
        rw [norm_mul,AddChar.norm_apply,one_mul]
        simpa only [AddChar.compAddMonoidHom_apply,QuotientAddGroup.mk'_apply] using
          hbound (ψ.compAddMonoidHom (QuotientAddGroup.mk' H))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,AddChar.card_eq]
  calc
    _ ≤ (Fintype.card (G ⧸ H) : ℝ)⁻¹*((Fintype.card (G ⧸ H) : ℝ)*C) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = C := by rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := G ⧸ H)),one_mul]

variable {F : Type*} [Field F]

/-- Reciprocal image of a polynomial residue, defined for all inputs and used on units. -/
noncomputable def primeProgressionReciprocalResidue (M a A : F[X]) : AdjoinRoot M :=
  Ring.inverse (AdjoinRoot.mk M A)*AdjoinRoot.mk M a

/-- The additive subgroup of residues represented by polynomials of degree below `ℓ`. -/
noncomputable def primeProgressionLowDegreeSubgroup (M : F[X]) (ℓ : ℕ) : AddSubgroup (AdjoinRoot M) :=
  (degreeLT F ℓ).toAddSubgroup.map (AdjoinRoot.mk M).toAddMonoidHom

/-- Multiplicative congruence becomes equality with the reciprocal residue. -/
theorem primeProgression_congr_iff_reciprocal {M A : F[X]} (hAM : IsCoprime A M)
    (a B : F[X]) : M∣A*B-a ↔ AdjoinRoot.mk M B=primeProgressionReciprocalResidue M a A := by
  have hu : IsUnit (AdjoinRoot.mk M A) := by
    have hh := hAM.map (AdjoinRoot.mk M)
    rwa [AdjoinRoot.mk_self,isCoprime_zero_right] at hh
  rw [←AdjoinRoot.mk_eq_mk,map_mul]
  dsimp only [primeProgressionReciprocalResidue]
  constructor
  · intro h
    calc
      _ = Ring.inverse (AdjoinRoot.mk M A)*(AdjoinRoot.mk M A*AdjoinRoot.mk M B) :=
        (Ring.inverse_mul_cancel_left _ _ hu).symm
      _ = _ := by rw [h]
  · intro h
    rw [h,Ring.mul_inverse_cancel_left _ _ hu]

/-- A reciprocal residue has a monic degree-`ℓ` representative exactly when its
translate by `X^ℓ` lies in the low-degree additive subgroup. -/
theorem exists_primeProgressionFactor_iff_coset {M A : F[X]} (hAM : IsCoprime A M)
    (a : F[X]) (ℓ : ℕ) :
    (∃ B : MonicDegree F ℓ, M∣A*B.val-a) ↔
      primeProgressionReciprocalResidue M a A-AdjoinRoot.mk M (X^ℓ)∈
        primeProgressionLowDegreeSubgroup M ℓ := by
  constructor
  · rintro ⟨B,hB⟩
    let r := monicEquivDegreeLT ℓ B
    have he : X^ℓ+r.val=B.val := by
      exact congrArg Subtype.val ((monicEquivDegreeLT ℓ).symm_apply_apply B)
    have hx := (primeProgression_congr_iff_reciprocal hAM a B.val).mp hB
    apply AddSubgroup.mem_map.mpr
    refine ⟨r.val,r.prop,?_⟩
    change AdjoinRoot.mk M r.val = _
    have hh : AdjoinRoot.mk M (X^ℓ)+AdjoinRoot.mk M r.val=
        primeProgressionReciprocalResidue M a A := by rw [←map_add,he,hx]
    exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using hh)
  · intro h
    obtain ⟨r,hr,he⟩ := AddSubgroup.mem_map.mp h
    let B : MonicDegree F ℓ := (monicEquivDegreeLT ℓ).symm ⟨r,hr⟩
    refine ⟨B,(primeProgression_congr_iff_reciprocal hAM a B.val).mpr ?_⟩
    change AdjoinRoot.mk M (X^ℓ+r)=_
    change AdjoinRoot.mk M r=primeProgressionReciprocalResidue M a A-AdjoinRoot.mk M (X^ℓ) at he
    rw [map_add,he]
    abel

/-- Below the modulus degree, its residue map is injective on a monic stratum. -/
theorem primeProgression_monic_mk_injective {M : F[X]} (hM : M.Monic) {ℓ : ℕ}
    (hℓ : ℓ< M.natDegree) :
    Function.Injective (fun B : MonicDegree F ℓ => AdjoinRoot.mk M B.val) := by
  intro B D h
  have hB : B.val.degree< M.degree := by
    rw [degree_eq_natDegree B.prop.1.ne_zero,B.prop.2,degree_eq_natDegree hM.ne_zero]
    exact_mod_cast hℓ
  have hD : D.val.degree< M.degree := by
    rw [degree_eq_natDegree D.prop.1.ne_zero,D.prop.2,degree_eq_natDegree hM.ne_zero]
    exact_mod_cast hℓ
  have hh := congrArg (AdjoinRoot.modByMonicHom hM) h
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hM).mpr hB,(modByMonic_eq_self_iff hM).mpr hD] at hh
  exact Subtype.ext hh

/-- In the large-divisor range, the complementary-factor count is precisely a
zero-one coset indicator. No finite-field hypothesis is needed for this identity. -/
theorem primeProgressionFactorCount_eq_coset_indicator {M A : F[X]} (hM : M.Monic)
    (hAM : IsCoprime A M) (a : F[X]) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) :
    primeProgressionFactorCount M a A ℓ =
      if primeProgressionReciprocalResidue M a A-AdjoinRoot.mk M (X^ℓ)∈
        primeProgressionLowDegreeSubgroup M ℓ then 1 else 0 := by
  classical
  have hsub : Subsingleton {B : MonicDegree F ℓ // M∣A*B.val-a} := by
    refine ⟨fun B D => Subtype.ext (primeProgression_monic_mk_injective hM hℓ ?_)⟩
    change AdjoinRoot.mk M B.val.val=AdjoinRoot.mk M D.val.val
    rw [(primeProgression_congr_iff_reciprocal hAM a B.val.val).mp B.prop,
      (primeProgression_congr_iff_reciprocal hAM a D.val.val).mp D.prop]
  split_ifs with hx
  · obtain ⟨B,hB⟩ := (exists_primeProgressionFactor_iff_coset hAM a ℓ).mpr hx
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub,⟨⟨B,hB⟩⟩⟩
  · have hempty : IsEmpty {B : MonicDegree F ℓ // M∣A*B.val-a} :=
      ⟨fun B => hx ((exists_primeProgressionFactor_iff_coset hAM a ℓ).mp ⟨B.val,B.prop⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

variable [Finite F]

private theorem primeProgression_residue_finite {M : F[X]} (hM : M.Monic) :
    Finite (AdjoinRoot M) := by
  let : Finite (degreeLT F M.natDegree) :=
    Finite.of_equiv (Fin M.natDegree → F) (degreeLTEquiv F M.natDegree).toEquiv.symm
  exact Finite.of_equiv (degreeLT F M.natDegree) (AdjoinRoot.degreeLTEquiv hM).toEquiv

/-- The complementary-factor sum is exactly a coset-restricted reciprocal sum. -/
theorem primeProgressionFactorSum_eq_coset {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (k : ℕ) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) :
    (∑' A : MonicDegree F k, (moebius A.val : ℂ)*(primeProgressionFactorCount M a A.val ℓ : ℂ)) =
    ∑' A : {A : MonicDegree F k // IsCoprime A.val M},
      if primeProgressionReciprocalResidue M a A.val.val-AdjoinRoot.mk M (X^ℓ)∈
        primeProgressionLowDegreeSubgroup M ℓ then (moebius A.val.val : ℂ) else 0 := by
  let := Fintype.ofFinite (MonicDegree F k)
  let := Fintype.ofFinite {A : MonicDegree F k // IsCoprime A.val M}
  simp only [tsum_fintype]
  calc
    _ = ∑ A : MonicDegree F k, if IsCoprime A.val M then
        (moebius A.val : ℂ)*(primeProgressionFactorCount M a A.val ℓ : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      split_ifs with hc
      · rfl
      · rw [primeProgressionFactorCount_of_not_coprime ha hc]
        simp
    _ = ∑ A : {A : MonicDegree F k // IsCoprime A.val M},
        (moebius A.val.val : ℂ)*(primeProgressionFactorCount M a A.val.val ℓ : ℂ) := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [primeProgressionFactorCount_eq_coset_indicator hM A.prop a hℓ]
      split_ifs <;> simp

/-- Exact normalized Fourier completion of the large-divisor factor sum. Its
normalization cancels the number of quotient characters in a uniform norm bound. -/
theorem primeProgressionFactorSum_eq_fourier {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (k : ℕ) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) :
    (∑' A : MonicDegree F k, (moebius A.val : ℂ)*(primeProgressionFactorCount M a A.val ℓ : ℂ)) =
      (Nat.card (AdjoinRoot M ⧸ primeProgressionLowDegreeSubgroup M ℓ) : ℂ)⁻¹ *
        ∑' ψ : AddChar (AdjoinRoot M ⧸ primeProgressionLowDegreeSubgroup M ℓ) ℂ,
          ψ (-(QuotientAddGroup.mk (AdjoinRoot.mk M (X^ℓ)))) *
            ∑' A : {A : MonicDegree F k // IsCoprime A.val M},
              (moebius A.val.val : ℂ)*
                ψ (QuotientAddGroup.mk (primeProgressionReciprocalResidue M a A.val.val)) := by
  let : Finite (AdjoinRoot M) := primeProgression_residue_finite hM
  let := Fintype.ofFinite (AdjoinRoot M)
  let := Fintype.ofFinite {A : MonicDegree F k // IsCoprime A.val M}
  rw [primeProgressionFactorSum_eq_coset hM ha k hℓ]
  simpa only [tsum_fintype,Nat.card_eq_fintype_card] using weighted_coset_fourier
    (primeProgressionLowDegreeSubgroup M ℓ)
    (fun A : {A : MonicDegree F k // IsCoprime A.val M} => primeProgressionReciprocalResidue M a A.val.val)
    (fun A => (moebius A.val.val : ℂ)) (AdjoinRoot.mk M (X^ℓ))

/-- A bound for all reciprocal additive-character sums transfers to the factor
sum without an extra power of the residue-ring cardinality. -/
theorem norm_primeProgressionFactorSum_le {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (k : ℕ) {ℓ : ℕ} (hℓ : ℓ< M.natDegree) {C : ℝ}
    (hbound : ∀ ψ : AddChar (AdjoinRoot M) ℂ,
      ‖∑' A : {A : MonicDegree F k // IsCoprime A.val M},
        (moebius A.val.val : ℂ)*ψ (primeProgressionReciprocalResidue M a A.val.val)‖≤ C) :
    ‖∑' A : MonicDegree F k, (moebius A.val : ℝ)*(primeProgressionFactorCount M a A.val ℓ : ℝ)‖≤ C := by
  let : Finite (AdjoinRoot M) := primeProgression_residue_finite hM
  let := Fintype.ofFinite (AdjoinRoot M)
  let := Fintype.ofFinite {A : MonicDegree F k // IsCoprime A.val M}
  have hb : ‖∑' A : MonicDegree F k,
      (moebius A.val : ℂ)*(primeProgressionFactorCount M a A.val ℓ : ℂ)‖≤ C := by
    rw [primeProgressionFactorSum_eq_coset hM ha k hℓ,tsum_fintype]
    apply weighted_coset_fourier_norm_le
    intro ψ
    simpa only [tsum_fintype] using hbound ψ
  have he : Complex.ofReal (∑' A : MonicDegree F k,
      (moebius A.val : ℝ)*(primeProgressionFactorCount M a A.val ℓ : ℝ)) =
      ∑' A : MonicDegree F k, (moebius A.val : ℂ)*(primeProgressionFactorCount M a A.val ℓ : ℂ) := by
    simp only [Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_natCast]
  rw [←he,Complex.norm_real] at hb
  exact hb

/-- The degree-`k` large-divisor contribution costs only its von Mangoldt weight `k`. -/
theorem norm_primeProgressionDivisorDegreeTerm_le {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (d k : ℕ) (hℓ : M.natDegree+d-k< M.natDegree) {C : ℝ}
    (hbound : ∀ ψ : AddChar (AdjoinRoot M) ℂ,
      ‖∑' A : {A : MonicDegree F k // IsCoprime A.val M},
        (moebius A.val.val : ℂ)*ψ (primeProgressionReciprocalResidue M a A.val.val)‖≤ C) :
    ‖primeProgressionDivisorDegreeTerm M a d k‖≤(k : ℝ)*C := by
  rw [primeProgressionDivisorDegreeTerm,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (norm_primeProgressionFactorSum_le hM ha k hℓ hbound)
    (Nat.cast_nonneg k)

end ChowlaAndTwinPrimeOverFqT
