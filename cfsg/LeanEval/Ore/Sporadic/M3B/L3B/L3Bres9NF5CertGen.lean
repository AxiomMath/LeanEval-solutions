module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Cert

/-!
# `pair_cover_data`: generic certificate for a pair `(A, D)` with `D` of order `4`

For `A` of Jordan type `(6,0)` (`(A-1)² = 0`) and `D⁴ = 1`, the solution space of `PairHyp` is
parametrised by `e ∈ 𝔽₃¹²` (`(b3, b2) = e · (B3 | B2)`), `b = b2 + b3 D = e · Bb`, with
`Bb = Pk · Cm + Ub · (S - 1)`, `S = A D`, so only the `3²` classes `c = e · Pk` matter.  Each class
is covered by a `T` (`PairCertM`, `TCert`, `RowOk2`) or has `q(b3) = 0`, the quadratic form
`q` being controlled by the `2 × 2` block `H2` of its polar form.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

/-- the `12 × 2` inclusion of the first two coordinates -/
def PkM : Matrix (Fin 12) (Fin 2) (ZMod 3) := Matrix.of fun i j => if i.1 = j.1 then 1 else 0

private theorem mfix_add_rank' (A : GL (Fin 12) (ZMod 3)) :
    mfix A + Matrix.rank ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 12 := by
  rw [mfix_eq_finrank_ker, Matrix.rank]
  have := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
  simp at this
  rw [Matrix.toLin'_apply'] at *
  omega

/-- a `5 × 5` identity minor certificate gives `mfix T ≠ 8`. -/
theorem mfix_ne_eight_of_minor (T : GL (Fin 12) (ZMod 3)) (Z : Matrix (Fin 5) (Fin 12) (ZMod 3))
    (W : Matrix (Fin 12) (Fin 5) (ZMod 3))
    (h : Z * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * W = 1) : mfix T ≠ 8 := by
  have h1 := mfix_add_rank' T
  have h2 : (5 : ℕ) ≤ Matrix.rank ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    have := (Matrix.rank_mul_le_left (Z * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) W).trans
      ((Matrix.rank_mul_le_right Z ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)))
    rw [h, Matrix.rank_one] at this
    simpa using this
  omega

theorem mfix_one_gen : mfix (1 : GL (Fin 12) (ZMod 3)) = 12 := by
  have := mfix_add_rank' 1
  simpa using this

/-- polar-form facts: `q(e B3) = e Gm e` and `2 q = e (Gm + Gmᵀ) e`. -/
theorem cubeQ_vecMul (Am B3 : Matrix (Fin 12) (Fin 12) (ZMod 3)) (e : Fin 12 → ZMod 3) :
    cubeQ Am (e ᵥ* B3) = e ⬝ᵥ ((B3 * tbM * (B3 * Am)ᵀ) *ᵥ e) := by
  unfold cubeQ
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

theorem dot_mulVec_transpose (G : Matrix (Fin 12) (Fin 12) (ZMod 3)) (e : Fin 12 → ZMod 3) :
    e ⬝ᵥ (G *ᵥ e) = e ⬝ᵥ (Gᵀ *ᵥ e) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm e (e ᵥ* G), ← Matrix.dotProduct_mulVec]

theorem two_cubeQ (Am B3 : Matrix (Fin 12) (Fin 12) (ZMod 3)) (e : Fin 12 → ZMod 3) :
    2 * cubeQ Am (e ᵥ* B3) =
      e ⬝ᵥ (((B3 * tbM * (B3 * Am)ᵀ) + (B3 * tbM * (B3 * Am)ᵀ)ᵀ) *ᵥ e) := by
  rw [cubeQ_vecMul, Matrix.add_mulVec, dotProduct_add, ← dot_mulVec_transpose, two_mul]

theorem quad_block (Hs : Matrix (Fin 12) (Fin 12) (ZMod 3)) (H2 : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hH : Hs = PkM * H2 * PkMᵀ) (e : Fin 12 → ZMod 3) :
    e ⬝ᵥ (Hs *ᵥ e) = (e ᵥ* PkM) ⬝ᵥ (H2 *ᵥ (e ᵥ* PkM)) := by
  rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

/-- the algebraic part of the certificate -/
def PairCertM (Am Dm B3 B2 E3 E2 F2 F3 G2 G3 Ub : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (Cm : Matrix (Fin 2) (Fin 12) (ZMod 3)) : Prop :=
  (Am - 1) * (Am - 1) = 0 ∧
  1 - E3 * B3 = (Dm - 1) * F3 ∧
  -(E2 * B3) = (1 + Dm + Dm * Dm + Dm * Dm * Dm) * F2 - (Am - 1) * F3 ∧
  -(E3 * B2) = (Dm - 1) * G3 ∧
  1 - E2 * B2 = (1 + Dm + Dm * Dm + Dm * Dm * Dm) * G2 - (Am - 1) * G3 ∧
  B2 + B3 * Dm = PkM * Cm + Ub * (Am * Dm - 1) ∧
  ((B3 * tbM * (B3 * Am)ᵀ) + (B3 * tbM * (B3 * Am)ᵀ)ᵀ) =
    PkM * (PkMᵀ * ((B3 * tbM * (B3 * Am)ᵀ) + (B3 * tbM * (B3 * Am)ᵀ)ᵀ) * PkM) * PkMᵀ

instance (Am Dm B3 B2 E3 E2 F2 F3 G2 G3 Ub : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (Cm : Matrix (Fin 2) (Fin 12) (ZMod 3)) :
    Decidable (PairCertM Am Dm B3 B2 E3 E2 F2 F3 G2 G3 Ub Cm) := by
  unfold PairCertM; infer_instance

/-- an involution `T ≠ 1` commuting with `S = A D`, in `ρ(H0)` via a word, with a `5×5` minor -/
def TCert (S : Matrix (Fin 12) (Fin 12) (ZMod 3)) (wT : List ℤ) (Tl Zl Wl : List ℕ) : Prop :=
  letterOk wT ∧ cMat (mkM 12 12 Tl) = Wc wT ∧ mkM 12 12 Tl * mkM 12 12 Tl = 1 ∧
    mkM 12 12 Tl ≠ 1 ∧ mkM 12 12 Tl * S = S * mkM 12 12 Tl ∧
    mkM 5 12 Zl * (mkM 12 12 Tl - 1) * mkM 12 5 Wl = 1

instance (S : Matrix (Fin 12) (Fin 12) (ZMod 3)) (wT : List ℤ) (Tl Zl Wl : List ℕ) :
    Decidable (TCert S wT Tl Zl Wl) := by unfold TCert; infer_instance

/-- row `i` of the class table: a `T_j` with `v`, or (`j = nT`) the `q`-alternative. -/
def RowOk2 (Cm : Matrix (Fin 2) (Fin 12) (ZMod 3)) (NL : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (H2 : Matrix (Fin 2) (Fin 2) (ZMod 3)) (Tls : List (List ℕ)) (tabj tabv : List ℕ) (i : ℕ) :
    Prop :=
  (tabj.getD i 0 < Tls.length ∧
    vecOf (tabv.getD i 0) ᵥ* (mkM 12 12 (Tls.getD (tabj.getD i 0) []) + 1) = 0 ∧
    cdig 2 i ᵥ* (Cm * (mkM 12 12 (Tls.getD (tabj.getD i 0) []) - 1)) =
      vecOf (tabv.getD i 0) ᵥ* NL) ∨
  (tabj.getD i 0 = Tls.length ∧ cdig 2 i ⬝ᵥ (H2 *ᵥ cdig 2 i) = 0)

instance (Cm : Matrix (Fin 2) (Fin 12) (ZMod 3)) (NL : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (H2 : Matrix (Fin 2) (Fin 2) (ZMod 3)) (Tls : List (List ℕ)) (tabj tabv : List ℕ) (i : ℕ) :
    Decidable (RowOk2 Cm NL H2 Tls tabj tabv i) := by unfold RowOk2; infer_instance

/-- **Soundness**: the certificate gives `PairReduced` for `e = 2`. -/
theorem pairReduced_two_of_cert {wA wD : List ℤ} {Al Dl B3l B2l E3l E2l F2l F3l G2l G3l Cml Ubl : List ℕ}
    {Twl : List (List ℤ)} {Tls Zls Wls : List (List ℕ)} {tabj tabv : List ℕ}
    (hwA : letterOk wA) (hAc : cMat (mkM 12 12 Al) = Wc wA)
    (hwD : letterOk wD) (hDc : cMat (mkM 12 12 Dl) = Wc wD)
    (hM : PairCertM (mkM 12 12 Al) (mkM 12 12 Dl) (mkM 12 12 B3l) (mkM 12 12 B2l) (mkM 12 12 E3l)
      (mkM 12 12 E2l) (mkM 12 12 F2l) (mkM 12 12 F3l) (mkM 12 12 G2l) (mkM 12 12 G3l)
      (mkM 12 12 Ubl) (mkM 2 12 Cml))
    (hT : ∀ j < Tls.length, TCert (mkM 12 12 Al * mkM 12 12 Dl) (Twl.getD j []) (Tls.getD j [])
      (Zls.getD j []) (Wls.getD j []))
    (hrow : ∀ i < 9, RowOk2 (mkM 2 12 Cml) (mkM 12 12 Al * mkM 12 12 Dl - 1)
      (PkMᵀ * ((mkM 12 12 B3l * tbM * (mkM 12 12 B3l * mkM 12 12 Al)ᵀ) +
        (mkM 12 12 B3l * tbM * (mkM 12 12 B3l * mkM 12 12 Al)ᵀ)ᵀ) * PkM) Tls tabj tabv i)
    (hD4 : mkM 12 12 Dl * mkM 12 12 Dl * mkM 12 12 Dl * mkM 12 12 Dl = 1) :
    PairReduced (Wg wA) (Wg wD) 2 := by
  intro b3 b2 hyp
  unfold PairHyp at hyp
  obtain ⟨-, -, -, -, -, -, -, -, h2, h3⟩ := hyp
  have hA : ((Wg wA : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = mkM 12 12 Al :=
    cMat_inj (by rw [cMat_Wg wA hwA, hAc])
  have hD : ((Wg wD : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = mkM 12 12 Dl :=
    cMat_inj (by rw [cMat_Wg wD hwD, hDc])
  rw [hD] at h2
  rw [hA, hD] at h3
  obtain ⟨hAA, hF1, hF2, hF3, hF4, hBb, hHs⟩ := hM
  generalize mkM 12 12 Al = Am at *
  generalize mkM 12 12 Dl = Dm at *
  generalize mkM 12 12 B3l = B3 at *
  generalize mkM 12 12 B2l = B2 at *
  generalize mkM 12 12 E3l = E3 at *
  generalize mkM 12 12 E2l = E2 at *
  generalize mkM 12 12 F2l = F2 at *
  generalize mkM 12 12 F3l = F3 at *
  generalize mkM 12 12 G2l = G2 at *
  generalize mkM 12 12 G3l = G3 at *
  generalize mkM 12 12 Ubl = Ub at *
  generalize mkM 2 12 Cml = Cm at *
  have hND : b2 ᵥ* (1 + Dm + Dm * Dm + Dm * Dm * Dm) = 0 := by
    have : ∑ i ∈ Finset.range (2 ^ 2), Dm ^ i = 1 + Dm + Dm * Dm + Dm * Dm * Dm := by
      simp [Finset.sum_range_succ, pow_succ, mul_assoc]
    rwa [this] at h2
  have hc3 : b3 ᵥ* (Dm - 1) = b2 ᵥ* (Am - 1) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one,
      sub_eq_sub_iff_add_eq_add, h3, add_comm]
  set D1 := Dm - 1 with hD1
  set N := Am - 1 with hN
  set ND := 1 + Dm + Dm * Dm + Dm * Dm * Dm with hNDdef
  set NL := Am * Dm - 1 with hNL
  set e := b3 ᵥ* E3 + b2 ᵥ* E2 with he
  have hb3 : e ᵥ* B3 = b3 := by
    have e1 : E3 * B3 = 1 - D1 * F3 := by rw [← hF1]; abel
    have e2 : E2 * B3 = N * F3 - ND * F2 := by
      rw [← neg_neg (E2 * B3), hF2, neg_sub]
    calc e ᵥ* B3 = b3 ᵥ* (E3 * B3) + b2 ᵥ* (E2 * B3) := by
          rw [he, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      _ = b3 := by
          simp only [e1, e2, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hc3, hND,
            Matrix.zero_vecMul]
          abel
  have hb2 : e ᵥ* B2 = b2 := by
    have e3 : E3 * B2 = -(D1 * G3) := by rw [← hF3, neg_neg]
    have e4 : E2 * B2 = 1 - (ND * G2 - N * G3) := by rw [← hF4]; abel
    calc e ᵥ* B2 = b3 ᵥ* (E3 * B2) + b2 ᵥ* (E2 * B2) := by
          rw [he, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      _ = b2 := by
          simp only [e3, e4, Matrix.vecMul_neg, Matrix.vecMul_sub, Matrix.vecMul_one,
            ← Matrix.vecMul_vecMul, hc3, hND, Matrix.zero_vecMul]
          abel
  have hbdec : b2 + b3 ᵥ* Dm = (e ᵥ* PkM) ᵥ* Cm + (e ᵥ* Ub) ᵥ* NL := by
    have hb : b2 + b3 ᵥ* Dm = e ᵥ* (B2 + B3 * Dm) := by
      rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hb2, hb3]
    rw [hb, hBb, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  generalize hc : e ᵥ* PkM = c at *
  generalize hu : e ᵥ* Ub = u at *
  obtain ⟨hlt, hdc⟩ := enc_spec 2 c
  have hr := hrow (enc 2 c) (lt_of_lt_of_eq hlt (by norm_num))
  unfold RowOk2 at hr
  rw [hdc] at hr
  rcases hr with ⟨hj, hv1, hv2⟩ | ⟨hj, hq⟩
  · obtain ⟨hlw, hcT, hT2, hT1, hTS, hZ⟩ := hT _ hj
    have hTg : ((Wg (Twl.getD (tabj.getD (enc 2 c) 0) []) : GL (Fin 12) (ZMod 3)) :
        Matrix (Fin 12) (Fin 12) (ZMod 3)) =
        mkM 12 12 (Tls.getD (tabj.getD (enc 2 c) 0) []) :=
      cMat_inj (by rw [cMat_Wg _ hlw, hcT])
    generalize mkM 12 12 (Tls.getD (tabj.getD (enc 2 c) 0) []) = Tm at *
    refine Or.inl ⟨Wg (Twl.getD (tabj.getD (enc 2 c) 0) []),
      Wg_mem rhoH0.range (gen_mem_range _ (by simp)) (gen_mem_range _ (by simp))
        (gen_mem_range _ (by simp)) _, ?_, ?_, ?_, ?_,
      vecOf (tabv.getD (enc 2 c) 0) + u ᵥ* (Tm - 1), ?_, ?_⟩
    · exact Units.ext (by rw [Units.val_mul, hTg, hT2, Units.val_one])
    · exact fun h => hT1 (by rw [← hTg, h, Units.val_one])
    · exact mfix_ne_eight_of_minor _ _ _ (by rw [hTg]; exact hZ)
    · exact Units.ext (by simp only [Units.val_mul, hTg, hA, hD]; exact hTS)
    · have hsq : (Tm - 1) * (Tm + 1) = 0 := by
        have : (Tm - 1) * (Tm + 1) = Tm * Tm - 1 := by noncomm_ring
        rw [this, hT2, sub_self]
      rw [hTg, Matrix.add_vecMul, hv1, Matrix.vecMul_vecMul, hsq, Matrix.vecMul_zero, add_zero]
    · have hcomm : NL * (Tm - 1) = (Tm - 1) * NL := by
        rw [hNL]
        simp only [sub_mul, mul_sub, mul_one, one_mul]
        rw [hTS]
        abel
      rw [hTg, Units.val_mul, hA, hD, hbdec, ← hNL]
      simp only [Matrix.add_vecMul, Matrix.vecMul_vecMul]
      rw [hv2, hcomm]
  · refine Or.inr ⟨by rw [hA]; exact hAA, ?_⟩
    rw [hA, ← hb3]
    have h := two_cubeQ Am B3 e
    rw [quad_block _ _ hHs e, hc, hq] at h
    have key : ∀ x : ZMod 3, 2 * x = 0 → x = 0 := by decide
    exact key _ h

end CFSG.LeanEval.Ore.M
