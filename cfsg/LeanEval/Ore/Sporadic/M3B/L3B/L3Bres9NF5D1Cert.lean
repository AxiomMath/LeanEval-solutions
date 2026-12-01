module

public import LeanEval.Ore.Sporadic.M3B.L3B.H9Cert
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.ConjMfix

/-!
# `pair_cover_data`, leaf D1: generic certificate machinery

`CoverR S A R` is the `D = 1` cover statement with the extra alternative `R b`; `coverR_of_cert`
is the `decide`-checkable certificate (as in `H9Cert.lean`, plus a rank certificate for
`mfix T ≠ 8` and an alternative on the `Cm`-classes), `pairReduced_D1_of` the bridge to
`PairReduced A 1 e`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.D1

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
  CFSG.LeanEval.Ore.M3B.N3
open scoped Matrix
open Module

/-- decoding of a word from a base-`7` numeral (least significant digit first; digits `1,2,3`
are the letters `1,2,3`, digits `4,5,6` are `-1,-2,-3`; `0` terminates). -/
def decW : ℕ → ℕ → List ℤ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else
      (if n % 7 ≤ 3 then ((n % 7 : ℕ) : ℤ) else -(((n % 7 : ℕ) : ℤ) - 3)) :: decW f (n / 7)

/-- a rank certificate `F (T-1) G = 1` with `F : 5 × 12` gives `mfix T ≠ 8`. -/
theorem mfix_ne_eight_of_cert (T : GL (Fin 12) (ZMod 3)) (F : Matrix (Fin 5) (Fin 12) (ZMod 3))
    (G : Matrix (Fin 12) (Fin 5) (ZMod 3))
    (h : F * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * G = 1) : mfix T ≠ 8 := by
  rw [mfix_eq_finrank_ker]
  have hr : 5 ≤ ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1).rank := by
    have := (Matrix.rank_mul_le_left (F * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) G).trans
      (Matrix.rank_mul_le_right F ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
    rw [h, Matrix.rank_one] at this
    simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
  have hA : finrank (ZMod 3) (LinearMap.range
      (Matrix.mulVecLin ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))) =
      ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1).rank := rfl
  simp only [finrank_fin_fun] at hrn
  have : finrank (ZMod 3) (LinearMap.ker
      (Matrix.toLin' ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))) =
      finrank (ZMod 3) (LinearMap.ker
        (Matrix.mulVecLin ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))) := rfl
  omega

/-- rank `4` from a factorisation `M = P Q` and a rank certificate `F M G = 1`. -/
theorem rank_eq_four_of (M : Matrix (Fin 12) (Fin 12) (ZMod 3)) (P : Matrix (Fin 12) (Fin 4) (ZMod 3))
    (Q : Matrix (Fin 4) (Fin 12) (ZMod 3)) (F : Matrix (Fin 4) (Fin 12) (ZMod 3))
    (G : Matrix (Fin 12) (Fin 4) (ZMod 3)) (hM : M = P * Q) (h : F * M * G = 1) : M.rank = 4 := by
  apply le_antisymm
  · rw [hM]
    refine (Matrix.rank_mul_le_left P Q).trans ?_
    simpa using Matrix.rank_le_width P
  · have := (Matrix.rank_mul_le_left (F * M) G).trans (Matrix.rank_mul_le_right F M)
    rw [h, Matrix.rank_one] at this
    simpa using this

/-! ### the cover predicate with an extra alternative -/

/-- the `D = 1` cover predicate: for every `b ∈ ker (1+A+A²)`, either the alternative `R b` holds
or an involution `T` of `S` with `mfix T ≠ 8` commuting with `A` covers `b`. -/
def CoverR (S : Subgroup GLt) (A : GLt) (R : (Fin 12 → ZMod 3) → Prop) : Prop :=
  ∀ b : Fin 12 → ZMod 3, b ᵥ* (1 + (A : Mat) + (A : Mat) ^ 2) = 0 → R b ∨
    ∃ T : GLt, T ∈ S ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧ T * A = A * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Mat) + 1) = 0 ∧
        b ᵥ* ((T : Mat) - 1) = v ᵥ* ((A : Mat) - 1)

theorem coverR_of_data {S : Subgroup GLt} {A : GLt} {k : ℕ}
    (Cm : Matrix (Fin k) (Fin 12) (ZMod 3)) (E : Matrix (Fin 12) (Fin k) (ZMod 3)) (F G : Mat)
    (hid : (1 : Mat) = E * Cm + F * ((A : Mat) - 1) + ((A : Mat) - 1) * ((A : Mat) - 1) * G)
    (R : (Fin 12 → ZMod 3) → Prop)
    (hR : ∀ (c : Fin k → ZMod 3) (w : Fin 12 → ZMod 3), R (c ᵥ* Cm) →
      R (c ᵥ* Cm + w ᵥ* ((A : Mat) - 1)))
    (htab : ∀ c : Fin k → ZMod 3, R (c ᵥ* Cm) ∨
      ∃ T : GLt, T ∈ S ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧ T * A = A * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Mat) + 1) = 0 ∧
        (c ᵥ* Cm) ᵥ* ((T : Mat) - 1) = v ᵥ* ((A : Mat) - 1)) : CoverR S A R := by
  intro b hb
  obtain ⟨N, hN⟩ : ∃ N : Mat, N = (A : Mat) - 1 := ⟨_, rfl⟩
  rw [← hN] at hid htab hR ⊢
  have h3 : (A : Mat) + (A : Mat) + (A : Mat) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    generalize (A : Mat) i j = x
    revert x; decide
  have h2 : (A : Mat) + (A : Mat) = -(A : Mat) := eq_neg_of_add_eq_zero_left h3
  have hsq : 1 + (A : Mat) + (A : Mat) ^ 2 = N * N := by
    rw [hN, pow_two]
    have : ((A : Mat) - 1) * ((A : Mat) - 1) = (A : Mat) * (A : Mat) - ((A : Mat) + (A : Mat)) + 1 := by
      noncomm_ring
    rw [this, h2]; abel
  have hb' : b ᵥ* (N * N) = 0 := by rw [← hsq]; exact hb
  have e1 : b = ((b ᵥ* E) ᵥ* Cm) + ((b ᵥ* F) ᵥ* N) := by
    have h := congrArg (fun M => b ᵥ* M) hid
    simp only [Matrix.vecMul_one, Matrix.vecMul_add] at h
    have h0 : b ᵥ* (N * N * G) = 0 := by rw [← Matrix.vecMul_vecMul, hb']; simp
    rw [h0, add_zero, ← Matrix.vecMul_vecMul b E Cm, ← Matrix.vecMul_vecMul b F N] at h
    exact h
  rcases htab (b ᵥ* E) with hq | ⟨T, hT, hT2, hT1, hTm, hTA, v, hv1, hv2⟩
  · left
    have h := hR (b ᵥ* E) (b ᵥ* F) hq
    rwa [← e1] at h
  right
  have hTN : (T : Mat) * N = N * (T : Mat) := by
    have : (T : Mat) * (A : Mat) = (A : Mat) * (T : Mat) := by
      rw [← Units.val_mul, ← Units.val_mul, hTA]
    rw [hN]; simp only [mul_sub, sub_mul, mul_one, one_mul, this]
  have hT2m : (T : Mat) * (T : Mat) = 1 := by rw [← Units.val_mul, hT2, Units.val_one]
  refine ⟨T, hT, hT2, hT1, hTm, hTA, v + (b ᵥ* F) ᵥ* ((T : Mat) - 1), ?_, ?_⟩
  · rw [Matrix.add_vecMul, hv1, Matrix.vecMul_vecMul]
    have : ((T : Mat) - 1) * ((T : Mat) + 1) = 0 := by
      have e : ((T : Mat) - 1) * ((T : Mat) + 1) = (T : Mat) * (T : Mat) - 1 := by noncomm_ring
      rw [e, hT2m, sub_self]
    rw [this]; simp
  · calc b ᵥ* ((T : Mat) - 1)
        = (((b ᵥ* E) ᵥ* Cm) + ((b ᵥ* F) ᵥ* N)) ᵥ* ((T : Mat) - 1) := by rw [← e1]
      _ = ((b ᵥ* E) ᵥ* Cm) ᵥ* ((T : Mat) - 1) + ((b ᵥ* F) ᵥ* N) ᵥ* ((T : Mat) - 1) := by
          rw [Matrix.add_vecMul]
      _ = v ᵥ* N + (b ᵥ* F) ᵥ* (N * ((T : Mat) - 1)) := by
          rw [hv2, Matrix.vecMul_vecMul]
      _ = (v + (b ᵥ* F) ᵥ* ((T : Mat) - 1)) ᵥ* N := by
          have : N * ((T : Mat) - 1) = ((T : Mat) - 1) * N := by
            simp only [mul_sub, sub_mul, mul_one, one_mul, hTN]
          rw [this, Matrix.add_vecMul, ← Matrix.vecMul_vecMul]

/-! ### the certificate -/

/-- the representative / decomposition part of the certificate -/
def CertA (wR : List ℤ) (Rl : List ℕ) (k : ℕ) (Cml El Fl Gl NL : List ℕ) : Prop :=
  letterOk wR ∧ cMat (mkM 12 12 Rl) = Wc wR ∧ mkM 12 12 NL = mkM 12 12 Rl - 1 ∧
  (1 : Mat) = mkM 12 k El * mkM k 12 Cml + mkM 12 12 Fl * mkM 12 12 NL +
    mkM 12 12 NL * mkM 12 12 NL * mkM 12 12 Gl

instance (wR : List ℤ) (Rl : List ℕ) (k : ℕ) (Cml El Fl Gl NL : List ℕ) :
    Decidable (CertA wR Rl k Cml El Fl Gl NL) := by unfold CertA; infer_instance

/-- the certificate of the `j`-th involution (word, matrix, `T+1`, `Cm (T-1)`, rank witness) -/
def TCert (Rl : List ℕ) (k : ℕ) (Cml : List ℕ) (Twl : List (List ℤ)) (Tls Tpl CTl Rkf Rkg : List (List ℕ))
    (j : ℕ) : Prop :=
  TOk Rl (Tls.getD j []) (Twl.getD j []) ∧
  mkM 12 12 (Tpl.getD j []) = mkM 12 12 (Tls.getD j []) + 1 ∧
  mkM k 12 (CTl.getD j []) = mkM k 12 Cml * (mkM 12 12 (Tls.getD j []) - 1) ∧
  mkM 5 12 (Rkf.getD j []) * (mkM 12 12 (Tls.getD j []) - 1) * mkM 12 5 (Rkg.getD j []) = 1

instance (Rl : List ℕ) (k : ℕ) (Cml : List ℕ) (Twl : List (List ℤ)) (Tls Tpl CTl Rkf Rkg : List (List ℕ))
    (j : ℕ) : Decidable (TCert Rl k Cml Twl Tls Tpl CTl Rkf Rkg j) := by
  unfold TCert; infer_instance

theorem coverR_of_cert {S : Subgroup GLt} (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S)
    {wR : List ℤ} {Rl : List ℕ} {k : ℕ} {Cml El Fl Gl NL : List ℕ}
    {Twl : List (List ℤ)} {Tls Tpl CTl Rkf Rkg : List (List ℕ)} {tab : List ℕ}
    (R : (Fin 12 → ZMod 3) → Prop)
    (hR : ∀ (c : Fin k → ZMod 3) (w : Fin 12 → ZMod 3), R (c ᵥ* mkM k 12 Cml) →
      R (c ᵥ* mkM k 12 Cml + w ᵥ* (((Wg wR : GLt) : Mat) - 1)))
    (hA : CertA wR Rl k Cml El Fl Gl NL)
    (hT : ∀ j < Tls.length, TCert Rl k Cml Twl Tls Tpl CTl Rkf Rkg j)
    (htab : ∀ i < 3 ^ k, R (cdig k i ᵥ* mkM k 12 Cml) ∨ RowOk k NL Tpl CTl Tls.length tab i) :
    CoverR S (Wg wR) R := by
  obtain ⟨hw, hRc, hNL, hid⟩ := hA
  have hAm : ((Wg wR : GLt) : Mat) = mkM 12 12 Rl :=
    cMat_inj (by rw [cMat_Wg wR hw, hRc])
  refine coverR_of_data (mkM k 12 Cml) (mkM 12 k El) (mkM 12 12 Fl) (mkM 12 12 Gl)
    (by rw [hAm, ← hNL]; exact hid) R hR ?_
  intro c
  obtain ⟨hlt, hdc⟩ := enc_spec k c
  rcases htab _ hlt with hq | ⟨hj, hv1, hv2⟩
  · left; rw [hdc] at hq; exact hq
  right
  rw [hdc] at hv2
  set j := tab.getD (enc k c) 0 / 3 ^ 12 with hjdef
  obtain ⟨⟨hlw, hcT, hT2, hT1, hTR⟩, hTp, hCT, hrk⟩ := hT j hj
  have hTg : ((Wg (Twl.getD j []) : GLt) : Mat) = mkM 12 12 (Tls.getD j []) :=
    cMat_inj (by rw [cMat_Wg _ hlw, hcT])
  refine ⟨Wg (Twl.getD j []), Wg_mem S h1 h2 h3 _, ?_, ?_, ?_, ?_,
    N3.vecOf (tab.getD (enc k c) 0 % 3 ^ 12), ?_, ?_⟩
  · apply Units.ext; rw [Units.val_mul, hTg, hT2, Units.val_one]
  · intro e; apply hT1; rw [← hTg, e, Units.val_one]
  · exact mfix_ne_eight_of_cert _ _ _ (by rw [hTg]; exact hrk)
  · apply Units.ext; rw [Units.val_mul, Units.val_mul, hTg, hAm, hTR]
  · rw [hTg, ← hTp]; exact hv1
  · rw [hTg, hAm, Matrix.vecMul_vecMul, ← hCT, ← hNL]; exact hv2

/-! ### chunked `decide` checks -/

/-- `P` holds on `s, …, s + n - 1`. -/
def ChunkOk (P : ℕ → Prop) (s n : ℕ) : Prop := ∀ i < n, P (s + i)

theorem ChunkOk.add {P : ℕ → Prop} {s a b : ℕ} (h1 : ChunkOk P s a) (h2 : ChunkOk P (s + a) b) :
    ChunkOk P s (a + b) := by
  intro i hi
  by_cases h : i < a
  · exact h1 i h
  · have := h2 (i - a) (by omega)
    rwa [show s + a + (i - a) = s + i by omega] at this

theorem ChunkOk.all {P : ℕ → Prop} {n : ℕ} (h : ChunkOk P 0 n) : ∀ i < n, P i := by
  intro i hi
  simpa using h i hi

/-! ### the quadratic form `cubeQ` is constant on classes modulo `im (A - 1)` -/

/-- the quadratic form `b ↦ (b Q) · b` -/
def qf (Q : Mat) (b : Fin 12 → ZMod 3) : ZMod 3 := (b ᵥ* Q) ⬝ᵥ b

theorem cubeQ_eq (A : Mat) (b : Fin 12 → ZMod 3) : cubeQ A b = qf (tbM * A.transpose) b := by
  unfold cubeQ qf
  have h : b ᵥ* A = A.transpose *ᵥ b := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [h, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

theorem qf_add (Q : Mat) (u x : Fin 12 → ZMod 3) :
    qf Q (u + x) = qf Q u + (u ᵥ* (Q + Q.transpose)) ⬝ᵥ x + qf Q x := by
  have h : (x ᵥ* Q) ⬝ᵥ u = (u ᵥ* Q.transpose) ⬝ᵥ x := by
    rw [Matrix.vecMul_transpose, dotProduct_comm (Q *ᵥ u) x, Matrix.dotProduct_mulVec]
  unfold qf
  simp only [Matrix.add_vecMul, Matrix.vecMul_add, add_dotProduct, dotProduct_add]
  rw [h]; ring

theorem qf_alt (Z : Mat) (hZ : Z + Z.transpose = 0) (w : Fin 12 → ZMod 3) : qf Z w = 0 := by
  have h1 : qf Z.transpose w = qf Z w := by
    unfold qf
    rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  have h2 : Z.transpose = -Z := eq_neg_of_add_eq_zero_right hZ
  have h3 : qf Z.transpose w = - qf Z w := by
    rw [h2]; unfold qf; rw [Matrix.vecMul_neg, neg_dotProduct]
  have h4 : (2 : ZMod 3) * qf Z w = 0 := by
    rw [two_mul]; nth_rewrite 1 [← h1, h3]; exact neg_add_cancel _
  exact (mul_eq_zero.mp h4).resolve_left (by decide)

theorem cubeQ_shift (A N : Mat)
    (hS : (tbM * A.transpose + (tbM * A.transpose).transpose) * N.transpose = 0)
    (hZ : N * (tbM * A.transpose) * N.transpose + (N * (tbM * A.transpose) * N.transpose).transpose = 0)
    (u w : Fin 12 → ZMod 3) : cubeQ A (u + w ᵥ* N) = cubeQ A u := by
  rw [cubeQ_eq, cubeQ_eq, qf_add]
  have hN : w ᵥ* N = N.transpose *ᵥ w := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have h1 : (u ᵥ* (tbM * A.transpose + (tbM * A.transpose).transpose)) ⬝ᵥ (w ᵥ* N) = 0 := by
    rw [hN, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS]; simp
  have h2 : qf (tbM * A.transpose) (w ᵥ* N) = qf (N * (tbM * A.transpose) * N.transpose) w := by
    unfold qf
    conv_lhs => arg 2; rw [hN]
    rw [Matrix.dotProduct_mulVec]
    simp only [Matrix.vecMul_vecMul]
  rw [h1, h2, qf_alt _ hZ, add_zero, add_zero]

/-! ### the bridge -/

theorem pairReduced_D1_of {A : GL (Fin 12) (ZMod 3)} {R : (Fin 12 → ZMod 3) → Prop}
    (hcov : CoverR rhoH0.range A R)
    (hR : ∀ b, R b → ((A : Mat) - 1) * ((A : Mat) - 1) = 0 ∧ cubeQ (A : Mat) b = 0) (e : ℕ) :
    PairReduced A 1 e := by
  intro b3 b2 hyp
  obtain ⟨-, -, -, -, -, -, -, hb3, hb2, -⟩ := hyp
  have hb2' : b2 = 0 := by
    have hs : ∑ i ∈ Finset.range (2 ^ e), ((1 : GL (Fin 12) (ZMod 3)) : Mat) ^ i =
        ((2 ^ e : ℕ) : ZMod 3) • (1 : Mat) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, Units.val_one, one_pow,
        Finset.sum_const, Finset.card_range]
      by_cases h : i = j <;> simp [h]
    rw [hs, Matrix.vecMul_smul, Matrix.vecMul_one] at hb2
    have hne : ((2 ^ e : ℕ) : ZMod 3) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
      omega
    exact (smul_eq_zero.mp hb2).resolve_left hne
  rcases hcov b3 hb3 with hq | ⟨T, hT, hT2, hT1, hTm, hTA, v, hv1, hv2⟩
  · exact Or.inr (hR _ hq)
  · left
    refine ⟨T, hT, hT2, hT1, hTm, by simpa using hTA, v, hv1, ?_⟩
    rw [hb2']
    simpa using hv2

end CFSG.LeanEval.Ore.M.D1
