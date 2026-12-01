module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2FixAAux
public import Mathlib.Algebra.Polynomial.Roots

/-!
# `ree4_h2` P3: nondegenerate fix for orbit A (owner: P3/P4 Sonnet)

Analogue of untwisted `fix_nondegenerate` (`Lie/F4/GaussH2Fix.lean`) for the SL₂-orbit `A`, from
`rank_one_sl2`/`rank_one_sl2_explicit` (`Gauss/RankOneSL2.lean`), `H2Rad`, `H2Levi`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open Polynomial CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- A state `V T U` with `V = Y_A(c)·n`, `U = q·U_A(b)`, `T U_A(x) T⁻¹ = U_A(ε x)` that is not
`(b, c, ε) = (0, 0, 1)` has a conjugate `v' t' u'` (`v' ∈ V`, `t'` torus, `u'` unipotent) whose
`x 0` coordinate is nonzero.  (At most 2 bad conjugating parameters; `32 ≤ |K|`.) -/
theorem ree4_fixA (hK : Nat.card K = 2 ^ (2 * m + 1)) (hm : 2 ≤ m)
    {V T U n q : reeFixed ReeTag.F4 K m} {b c : K} {ε : Kˣ}
    (hn : n ∈ Ree4.negA hK (m := m)) (hV : V = reeF4Y hK c * n) (hT : T ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radA hK) (hU : U = q * reeUA hK b)
    (hε : ∀ x : K, T * reeUA hK x * T⁻¹ = reeUA hK ((ε : K) * x))
    (hnd : ¬ (b = 0 ∧ c = 0 ∧ (ε : K) = 1)) :
    ∃ (kk v' t' u' : reeFixed ReeTag.F4 K m) (b' : K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧ b' ≠ 0 ∧ HasC0 hK u' b' ∧
      kk * (V * T * U) * kk⁻¹ = v' * t' * u' := by
  classical
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  set ε' : Kˣ := ε⁻¹ with hε'd
  have hεε : (ε : K) * (ε' : K) = 1 := by
    rw [hε'd, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hε' : ∀ x : K, reeUA hK x * T = T * reeUA hK ((ε' : K) * x) := by
    intro x
    have := hε ((ε' : K) * x)
    have e : (ε : K) * ((ε' : K) * x) = x := by rw [← mul_assoc, hεε, one_mul]
    rw [e] at this
    calc reeUA hK x * T = (T * reeUA hK ((ε' : K) * x) * T⁻¹) * T := by rw [this]
      _ = _ := by group
  have hnd' : ¬ (b = 0 ∧ c = 0 ∧ (ε' : K) = 1) := by
    rintro ⟨hb, hc, he⟩
    apply hnd
    refine ⟨hb, hc, ?_⟩
    have : (ε : K) = (ε : K) * (ε' : K) := by rw [he, mul_one]
    rw [this, hεε]
  obtain ⟨P, hP⟩ : ∃ P : K[X], P = C b + C (b * c + (ε' : K) - 1) * X - C c * X ^ 2 := ⟨_, rfl⟩
  have hPne : P ≠ 0 := by
    intro h0
    have h0' : P.coeff 0 = b := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
    have h1' : P.coeff 1 = b * c + (ε' : K) - 1 := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_one]
    have h2' : P.coeff 2 = -c := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_one]
    rw [h0, coeff_zero] at h0' h1' h2'
    apply hnd'
    have hb : b = 0 := h0'.symm
    have hc : c = 0 := neg_eq_zero.1 h2'.symm
    refine ⟨hb, hc, ?_⟩
    rw [hb, hc] at h1'
    have : (ε' : K) - 1 = 0 := by simpa using h1'.symm
    exact sub_eq_zero.1 this
  have hPdeg : P.natDegree ≤ 2 := by rw [hP]; compute_degree!
  have hcard : 3 < Nat.card K := by
    rw [hK]
    calc 3 < 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨s, hs⟩ : ∃ s : K, s ∉ ({-c⁻¹} ∪ P.roots.toFinset : Finset K) := by
    by_contra hcon
    push Not at hcon
    haveI := Fintype.ofFinite K
    have h1 : P.roots.toFinset.card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
    have h3 : ({-c⁻¹} ∪ P.roots.toFinset : Finset K).card ≤ 3 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega
    have h4 : (Finset.univ : Finset K) ⊆ ({-c⁻¹} ∪ P.roots.toFinset : Finset K) :=
      fun w _ => hcon w
    have h5 := Finset.card_le_card h4
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h5
    omega
  have hs1 : s ≠ -c⁻¹ := fun e => hs (by simp [e])
  have hsP : P.eval s ≠ 0 := fun e => hs (by
    simp only [Finset.mem_union]; right
    exact Multiset.mem_toFinset.2 ((mem_roots hPne).2 e))
  have hν : 1 + s * c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · intro e; apply hs1; field_simp; linear_combination e
  obtain ⟨H, hH, key⟩ := Ree4.rank_one_sl2_explicit (m := m) hK
  set ν : Kˣ := Units.mk0 _ hν with hνd
  have e1 : reeUA hK s * reeF4Y hK c = reeF4Y hK (c / (1 + s * c)) * H ν *
      reeUA hK (s / (1 + s * c)) := key s c hν
  set a : K := (ε' : K) * (s / (1 + s * c)) with had
  have hn' := UA_conj_negA hK (s / (1 + s * c)) hn
  have hn'' := torus_conj_negA hK (hH ν).1 hn'
  refine ⟨reeUA hK s, reeF4Y hK (c / (1 + s * c)) * (H ν * (reeUA hK (s / (1 + s * c)) * n *
    (reeUA hK (s / (1 + s * c)))⁻¹) * (H ν)⁻¹), H ν * T,
    (reeUA hK a * q * (reeUA hK a)⁻¹) * reeUA hK a * reeUA hK b * (reeUA hK s)⁻¹,
    a + b + s, mul_mem (reeF4Y_mem hK _) (negA_le_V hK hn''), mul_mem (hH ν).1 hT, ?_, ?_, ?_, ?_⟩
  · have hqa := radA_normal hK (ucElt_mem_unip hK (Pi.single 0 a)) hq
    have := radA_le_unip hK hqa
    exact mul_mem (mul_mem (mul_mem this (ucElt_mem_unip hK _)) (ucElt_mem_unip hK _))
      (inv_mem (ucElt_mem_unip hK _))
  · have hN : a + b + s = P.eval s / (1 + s * c) := by
      rw [had, hP]; simp; field_simp; linear_combination (s + c * s ^ 2) * h2
    rw [hN]; exact div_ne_zero hsP hν
  · exact hasC0_mul_UA hK (radA_normal hK (ucElt_mem_unip hK (Pi.single 0 a)) hq) a b s
  · subst hV hU
    have hz : reeUA hK (s / (1 + s * c)) * T = T * reeUA hK a := hε' _
    calc reeUA hK s * (reeF4Y hK c * n * T * (q * reeUA hK b)) * (reeUA hK s)⁻¹
        = (reeUA hK s * reeF4Y hK c) * n * T * (q * reeUA hK b) * (reeUA hK s)⁻¹ := by group
      _ = (reeF4Y hK (c / (1 + s * c)) * H ν * reeUA hK (s / (1 + s * c))) * n * T *
            (q * reeUA hK b) * (reeUA hK s)⁻¹ := by rw [e1]
      _ = reeF4Y hK (c / (1 + s * c)) * H ν * (reeUA hK (s / (1 + s * c)) * n *
            (reeUA hK (s / (1 + s * c)))⁻¹) * (reeUA hK (s / (1 + s * c)) * T) *
            (q * reeUA hK b) * (reeUA hK s)⁻¹ := by group
      _ = reeF4Y hK (c / (1 + s * c)) * H ν * (reeUA hK (s / (1 + s * c)) * n *
            (reeUA hK (s / (1 + s * c)))⁻¹) * (T * reeUA hK a) *
            (q * reeUA hK b) * (reeUA hK s)⁻¹ := by rw [hz]
      _ = _ := by group

end CFSG.LeanEval.Ore
