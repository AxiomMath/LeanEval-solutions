module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Main

/-!
# Generic certificate machinery for `h9_cover_Pbar`

`CoverP S A` is the cover predicate (`H9Cover` of `LeafH9nonfree.lean` is `CoverP rhoH0.range`).
`coverP_of_data` is the linear-algebra reduction (decomposition `1 = E·Cm + F·N + N²·G` of the
cocycle space and a table over the complement coordinates); `CertOk` is a `decide`-checkable
certificate (flat digit lists for the matrices, words in the generators for membership), and
`coverP_of_cert` is its soundness.
-/

@[expose] public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- the cover predicate relative to a subgroup `S` of `GL₁₂(𝔽₃)` -/
def CoverP (S : Subgroup GLt) (A : GLt) : Prop :=
  ∀ b : Fin 12 → ZMod 3, b ᵥ* (1 + (A : Mat) + (A : Mat) ^ 2) = 0 →
    ∃ T : GLt, T ∈ S ∧ T * T = 1 ∧ T ≠ 1 ∧ T * A = A * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Mat) + 1) = 0 ∧
        b ᵥ* ((T : Mat) - 1) = v ᵥ* ((A : Mat) - 1)

/-- Cover from linear-algebra data: if `1 = E·Cm + F(A-1) + (A-1)²G` and a table gives for each
coefficient vector `c` an involution `T ∈ S` commuting with `A` and a witness `v`, then `CoverP
S A`. -/
theorem coverP_of_data {S : Subgroup GLt} {A : GLt} {k : ℕ}
    (Cm : Matrix (Fin k) (Fin 12) (ZMod 3)) (E : Matrix (Fin 12) (Fin k) (ZMod 3)) (F G : Mat)
    (hid : (1 : Mat) = E * Cm + F * ((A : Mat) - 1) + ((A : Mat) - 1) * ((A : Mat) - 1) * G)
    (htab : ∀ c : Fin k → ZMod 3, ∃ T : GLt, T ∈ S ∧ T * T = 1 ∧ T ≠ 1 ∧ T * A = A * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Mat) + 1) = 0 ∧
        (c ᵥ* Cm) ᵥ* ((T : Mat) - 1) = v ᵥ* ((A : Mat) - 1)) : CoverP S A := by
  intro b hb
  obtain ⟨N, hN⟩ : ∃ N : Mat, N = (A : Mat) - 1 := ⟨_, rfl⟩
  rw [← hN] at hid htab ⊢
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
  obtain ⟨T, hT, hT2, hT1, hTA, v, hv1, hv2⟩ := htab (b ᵥ* E)
  have hTN : (T : Mat) * N = N * (T : Mat) := by
    have : (T : Mat) * (A : Mat) = (A : Mat) * (T : Mat) := by
      rw [← Units.val_mul, ← Units.val_mul, hTA]
    rw [hN]; simp only [mul_sub, sub_mul, mul_one, one_mul, this]
  have hT2m : (T : Mat) * (T : Mat) = 1 := by rw [← Units.val_mul, hT2, Units.val_one]
  refine ⟨T, hT, hT2, hT1, hTA, v + (b ᵥ* F) ᵥ* ((T : Mat) - 1), ?_, ?_⟩
  · rw [Matrix.add_vecMul, hv1, Matrix.vecMul_vecMul]
    have : ((T : Mat) - 1) * ((T : Mat) + 1) = 0 := by
      have e : ((T : Mat) - 1) * ((T : Mat) + 1) = (T : Mat) * (T : Mat) - 1 := by noncomm_ring
      rw [e, hT2m, sub_self]
    rw [this]; simp
  · have hc : (T : Mat) - 1 = (T : Mat) - 1 := rfl
    calc b ᵥ* ((T : Mat) - 1)
        = (((b ᵥ* E) ᵥ* Cm) + ((b ᵥ* F) ᵥ* N)) ᵥ* ((T : Mat) - 1) := by rw [← e1]
      _ = ((b ᵥ* E) ᵥ* Cm) ᵥ* ((T : Mat) - 1) + ((b ᵥ* F) ᵥ* N) ᵥ* ((T : Mat) - 1) := by
          rw [Matrix.add_vecMul]
      _ = v ᵥ* N + (b ᵥ* F) ᵥ* (N * ((T : Mat) - 1)) := by
          rw [hv2, Matrix.vecMul_vecMul]
      _ = (v + (b ᵥ* F) ᵥ* ((T : Mat) - 1)) ᵥ* N := by
          have : N * ((T : Mat) - 1) = ((T : Mat) - 1) * N := by
            simp only [mul_sub, sub_mul, mul_one, one_mul, hTN]
          rw [this, Matrix.add_vecMul, ← Matrix.vecMul_vecMul]

/-! ### Data-level checks -/

/-- matrix from a flat row-major digit list -/
def mkM (r c : ℕ) (l : List ℕ) : Matrix (Fin r) (Fin c) (ZMod 3) :=
  Matrix.of fun i j => ((l.getD (i.1 * c + j.1) 0 : ℕ) : ZMod 3)

/-- vector of `3`-adic digits of `x` -/
def vecOf (x : ℕ) : Fin 12 → ZMod 3 := fun t => ((x / 3 ^ t.1 % 3 : ℕ) : ZMod 3)

/-- coordinates of `i` in base `3` -/
def cdig (k i : ℕ) : Fin k → ZMod 3 := fun t => ((i / 3 ^ t.1 % 3 : ℕ) : ZMod 3)

/-- inverse of `cdig` -/
def enc : (k : ℕ) → (Fin k → ZMod 3) → ℕ
  | 0, _ => 0
  | k + 1, c => (c 0).val + 3 * enc k (fun t => c t.succ)

/-- `enc k` encodes a vector in `𝔽₃^k` as a number `< 3^k`, inverted by `cdig k`. -/
theorem enc_spec : ∀ (k : ℕ) (c : Fin k → ZMod 3), enc k c < 3 ^ k ∧ cdig k (enc k c) = c := by
  intro k
  induction k with
  | zero => intro c; exact ⟨by simp [enc], funext fun t => t.elim0⟩
  | succ k ih =>
    intro c
    obtain ⟨hlt, hd⟩ := ih (fun t => c t.succ)
    have ha : (c 0).val < 3 := ZMod.val_lt _
    refine ⟨?_, ?_⟩
    · simp only [enc]; rw [pow_succ]; omega
    · funext t
      refine Fin.cases ?_ (fun s => ?_) t
      · simp only [cdig, enc, Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · have h1 := congrFun hd s
        simp only [cdig, enc] at h1 ⊢
        have h2 : ((c 0).val + 3 * enc k fun t => c t.succ) / 3 ^ (s.1 + 1) =
            (enc k fun t => c t.succ) / 3 ^ s.1 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          congr 1
          omega
        rw [Fin.val_succ, h2]
        exact h1

/-- The word uses only the six generator letters `±1, ±2, ±3`. -/
def letterOk (w : List ℤ) : Prop := ∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3]

instance (w : List ℤ) : Decidable (letterOk w) := by unfold letterOk; infer_instance

/-- an involution `T ≠ 1` commuting with `R`, given as a word -/
def TOk (Rl Tl : List ℕ) (wT : List ℤ) : Prop :=
  letterOk wT ∧ cMat (mkM 12 12 Tl) = Wc wT ∧ mkM 12 12 Tl * mkM 12 12 Tl = 1 ∧
    mkM 12 12 Tl ≠ 1 ∧ mkM 12 12 Tl * mkM 12 12 Rl = mkM 12 12 Rl * mkM 12 12 Tl

instance (Rl Tl : List ℕ) (wT : List ℤ) : Decidable (TOk Rl Tl wT) := by unfold TOk; infer_instance

/-- the table row for `i`: `j = row / 3^12`, `v = vecOf (row % 3^12)`; `Tpl j = T_j + 1` and
`CTl j = Cm · (T_j - 1)` are precomputed (checked once per `j` in `CertOk`), `NL = R - 1`. -/
def TabRow (k : ℕ) (NL : List ℕ) (Tpl CTl : List (List ℕ)) (row i : ℕ) : Prop :=
  vecOf (row % 3 ^ 12) ᵥ* mkM 12 12 (Tpl.getD (row / 3 ^ 12) []) = 0 ∧
    cdig k i ᵥ* mkM k 12 (CTl.getD (row / 3 ^ 12) []) = vecOf (row % 3 ^ 12) ᵥ* mkM 12 12 NL

instance (k : ℕ) (NL : List ℕ) (Tpl CTl : List (List ℕ)) (row i : ℕ) :
    Decidable (TabRow k NL Tpl CTl row i) := by unfold TabRow; infer_instance

/-- row `i` of the table is valid -/
def RowOk (k : ℕ) (NL : List ℕ) (Tpl CTl : List (List ℕ)) (nT : ℕ) (tab : List ℕ) (i : ℕ) : Prop :=
  tab.getD i 0 / 3 ^ 12 < nT ∧ TabRow k NL Tpl CTl (tab.getD i 0) i

instance (k : ℕ) (NL : List ℕ) (Tpl CTl : List (List ℕ)) (nT : ℕ) (tab : List ℕ) (i : ℕ) :
    Decidable (RowOk k NL Tpl CTl nT tab i) := by unfold RowOk; infer_instance

/-- the certificate for one type of representative, without the table -/
def CertBase (wR : List ℤ) (Rl : List ℕ) (k : ℕ) (Cml El Fl Gl : List ℕ)
    (Twl : List (List ℤ)) (Tls Tpl CTl : List (List ℕ)) (NL : List ℕ) : Prop :=
  letterOk wR ∧ cMat (mkM 12 12 Rl) = Wc wR ∧ mkM 12 12 NL = mkM 12 12 Rl - 1 ∧
  Twl.length = Tls.length ∧ Tpl.length = Tls.length ∧ CTl.length = Tls.length ∧
  (∀ j < Tls.length, TOk Rl (Tls.getD j []) (Twl.getD j []) ∧
    mkM 12 12 (Tpl.getD j []) = mkM 12 12 (Tls.getD j []) + 1 ∧
    mkM k 12 (CTl.getD j []) = mkM k 12 Cml * (mkM 12 12 (Tls.getD j []) - 1)) ∧
  (1 : Mat) = mkM 12 k El * mkM k 12 Cml + mkM 12 12 Fl * mkM 12 12 NL +
    mkM 12 12 NL * mkM 12 12 NL * mkM 12 12 Gl

instance (wR : List ℤ) (Rl : List ℕ) (k : ℕ) (Cml El Fl Gl : List ℕ)
    (Twl : List (List ℤ)) (Tls Tpl CTl : List (List ℕ)) (NL : List ℕ) :
    Decidable (CertBase wR Rl k Cml El Fl Gl Twl Tls Tpl CTl NL) := by
  unfold CertBase; infer_instance

/-- Assemble a bounded `∀ i < a+b+c` from three chunked checks (used to split kernel computations). -/
theorem forall_lt_of_chunks {P : ℕ → Prop} {a b c : ℕ} (ha : ∀ i < a, P i) (hb : ∀ i < b, P (a + i))
    (hc : ∀ i < c, P (a + b + i)) : ∀ i < a + b + c, P i := by
  intro i hi
  by_cases h1 : i < a
  · exact ha i h1
  by_cases h2 : i < a + b
  · have := hb (i - a) (by omega)
    rwa [show a + (i - a) = i by omega] at this
  · have := hc (i - (a + b)) (by omega)
    rwa [show a + b + (i - (a + b)) = i by omega] at this

/-- Cover from a decided certificate: `CertBase` together with all `RowOk` rows yields `CoverP S (Wg
wR)` for any `S ∋ gen1, gen2, gen3`. -/
theorem coverP_of_cert {S : Subgroup GLt} (h1 : gen1 ∈ S) (h2 : gen2 ∈ S) (h3 : gen3 ∈ S)
    {wR : List ℤ} {Rl : List ℕ} {k : ℕ} {Cml El Fl Gl : List ℕ}
    {Twl : List (List ℤ)} {Tls Tpl CTl : List (List ℕ)} {NL tab : List ℕ}
    (h : CertBase wR Rl k Cml El Fl Gl Twl Tls Tpl CTl NL)
    (htab : ∀ i < 3 ^ k, RowOk k NL Tpl CTl Tls.length tab i) : CoverP S (Wg wR) := by
  obtain ⟨hw, hRc, hNL, hl1, hl2, hl3, hT, hid⟩ := h
  have hA : ((Wg wR : GLt) : Mat) = mkM 12 12 Rl :=
    cMat_inj (by rw [cMat_Wg wR hw, hRc])
  refine coverP_of_data (mkM k 12 Cml) (mkM 12 k El) (mkM 12 12 Fl) (mkM 12 12 Gl)
    (by rw [hA, ← hNL]; exact hid) ?_
  intro c
  obtain ⟨hlt, hdc⟩ := enc_spec k c
  obtain ⟨hj, hv1, hv2⟩ := htab _ hlt
  rw [hdc] at hv2
  set j := tab.getD (enc k c) 0 / 3 ^ 12 with hjdef
  obtain ⟨⟨hlw, hcT, hT2, hT1, hTR⟩, hTp, hCT⟩ := hT j hj
  have hTg : ((Wg (Twl.getD j []) : GLt) : Mat) = mkM 12 12 (Tls.getD j []) :=
    cMat_inj (by rw [cMat_Wg _ hlw, hcT])
  refine ⟨Wg (Twl.getD j []), Wg_mem S h1 h2 h3 _, ?_, ?_, ?_,
    vecOf (tab.getD (enc k c) 0 % 3 ^ 12), ?_, ?_⟩
  · apply Units.ext; rw [Units.val_mul, hTg, hT2, Units.val_one]
  · intro e; apply hT1; rw [← hTg, e, Units.val_one]
  · apply Units.ext; rw [Units.val_mul, Units.val_mul, hTg, hA, hTR]
  · rw [hTg, ← hTp]; exact hv1
  · rw [hTg, hA, Matrix.vecMul_vecMul, ← hCT, ← hNL]; exact hv2

end CFSG.LeanEval.Ore.M3B.N3
