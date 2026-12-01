module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Cert

/-!
# `pair_cover_data`: generic certificate machinery for the cocycle coverage

For a pair `(A, D)` with `D² = 1` the hypotheses on `(b3, b2)` are *linear*.  `pairConcl_of_decomp`
reduces `PairConcl A D b3 b2` for all solutions to a finite table indexed by `c ∈ 𝔽₃^k`: a
decomposition `1 = E M + R + H G` (with `H` the constraint matrix) writes every solution as
`(c M) + (an element of Σ₀)`, `Σ₀` = solutions with `b ∈ im (S - 1)`; the second summand is
absorbed by the cover (`pairCover_add`) or kills the quadratic form (`QCond`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- `bb` is covered by an involution `T ∈ ρ(H0)` commuting with `S = A D`, `mfix T ≠ 8`. -/
def CoverVec (A D : GL (Fin 12) (ZMod 3)) (bb : Fin 12 → ZMod 3) : Prop :=
  ∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧
      T * (A * D) = (A * D) * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        bb ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        v ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)

/-- covers are stable under adding `im (S - 1)`. -/
theorem CoverVec.add_im {A D : GL (Fin 12) (ZMod 3)} {bb : Fin 12 → ZMod 3}
    (h : CoverVec A D bb) (w : Fin 12 → ZMod 3) :
    CoverVec A D (bb + w ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) := by
  obtain ⟨T, hT, h2, h1, hm, hTS, v, hv1, hv2⟩ := h
  refine ⟨T, hT, h2, h1, hm, hTS, v + w ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1), ?_, ?_⟩
  · have hT2 : (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (T : Matrix (Fin 12) (Fin 12) (ZMod 3))
        = 1 := by rw [← Units.val_mul, h2, Units.val_one]
    have hc : ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
        ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 := by
      have : ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
          ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) =
          (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 := by
        noncomm_ring
      rw [this, hT2, sub_self]
    rw [Matrix.add_vecMul, hv1, Matrix.vecMul_vecMul, hc]; simp
  · have hTSm : (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
        ((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
        ((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
          (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
      rw [← Units.val_mul, ← Units.val_mul, hTS]
    have hcm : (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
        ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
        (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hTSm]
      abel
    rw [Matrix.add_vecMul, hv2, Matrix.vecMul_vecMul, hcm, Matrix.add_vecMul,
      ← Matrix.vecMul_vecMul]

/-- global part of the "second alternative" side condition: `(A-1)² = 0` and the quadratic form
`q(b) = b (J Aᵀ) bᵀ` vanishes identically on `im [R11; R21]`. -/
def QGlob (A R11 R21 : Matrix (Fin 12) (Fin 12) (ZMod 3)) : Prop :=
  (A - 1) * (A - 1) = 0 ∧
  R11 * (tbM * Aᵀ) * R11ᵀ = 0 ∧ R11 * (tbM * Aᵀ) * R21ᵀ = 0 ∧
  R21 * (tbM * Aᵀ) * R11ᵀ = 0 ∧ R21 * (tbM * Aᵀ) * R21ᵀ = 0

/-- per-class part of the side condition: `q(u) = 0` and `u` is polar-orthogonal to
`im [R11; R21]`. -/
def QRow (A R11 R21 : Matrix (Fin 12) (Fin 12) (ZMod 3)) (u : Fin 12 → ZMod 3) : Prop :=
  cubeQ A u = 0 ∧
  u ᵥ* ((tbM * Aᵀ + (tbM * Aᵀ)ᵀ) * R11ᵀ) = 0 ∧ u ᵥ* ((tbM * Aᵀ + (tbM * Aᵀ)ᵀ) * R21ᵀ) = 0

noncomputable instance (A R11 R21 : Matrix (Fin 12) (Fin 12) (ZMod 3)) : Decidable (QGlob A R11 R21) := by
  unfold QGlob; infer_instance

noncomputable instance (A R11 R21 : Matrix (Fin 12) (Fin 12) (ZMod 3)) (u : Fin 12 → ZMod 3) :
    Decidable (QRow A R11 R21 u) := by
  unfold QRow; infer_instance

/-- The side condition for the "second alternative". -/
def QCond (A R11 R21 : Matrix (Fin 12) (Fin 12) (ZMod 3)) (u : Fin 12 → ZMod 3) : Prop :=
  QGlob A R11 R21 ∧ QRow A R11 R21 u

theorem cubeQ_eq (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) (b : Fin 12 → ZMod 3) :
    cubeQ A b = b ⬝ᵥ ((tbM * Aᵀ) *ᵥ b) := by
  unfold cubeQ
  rw [← Matrix.mulVec_transpose A b, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem qsplit (Q : Matrix (Fin 12) (Fin 12) (ZMod 3)) (u y : Fin 12 → ZMod 3) :
    (u + y) ⬝ᵥ (Q *ᵥ (u + y)) =
      u ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ ((Q + Qᵀ) *ᵥ y) + y ⬝ᵥ (Q *ᵥ y) := by
  have h : y ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Qᵀ *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.add_mulVec, h]
  abel

theorem cross_vec (Q R S : Matrix (Fin 12) (Fin 12) (ZMod 3)) (x z : Fin 12 → ZMod 3) :
    (x ᵥ* R) ⬝ᵥ (Q *ᵥ (z ᵥ* S)) = x ⬝ᵥ ((R * Q * Sᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_transpose S z, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem cross_u (Q R : Matrix (Fin 12) (Fin 12) (ZMod 3)) (u x : Fin 12 → ZMod 3)
    (h : u ᵥ* (Q * Rᵀ) = 0) : u ⬝ᵥ (Q *ᵥ (x ᵥ* R)) = 0 := by
  rw [← Matrix.mulVec_transpose R x, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h]
  simp

set_option maxHeartbeats 2000000 in
/-- **Reduction of `PairConcl` to a finite table.**  `Am, Dm` the matrices of `A, D`; hypotheses
`h11 … hW2` are the (decidable) matrix identities of the decomposition. -/
theorem pairConcl_of_decomp {A D : GL (Fin 12) (ZMod 3)} {k : ℕ}
    (M3 M2 : Matrix (Fin k) (Fin 12) (ZMod 3)) (E3 E2 : Matrix (Fin 12) (Fin k) (ZMod 3))
    (R11 R12 R21 R22 W1 W2 G11 G12 G21 G22 G31 G32 : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (h11 : (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E3 * M3 + R11 +
      (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) * G11
      + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * G31)
    (h12 : (0 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E3 * M2 + R12 +
      (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) * G12
      + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * G32)
    (h21 : (0 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E2 * M3 + R21 +
      ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) * G21
      + (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * G31)
    (h22 : (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E2 * M2 + R22 +
      ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) * G22
      + (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * G32)
    (hW1 : R11 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + R12 =
      W1 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
    (hW2 : R21 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + R22 =
      W2 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
    (htab : ∀ c : Fin k → ZMod 3,
      CoverVec A D (c ᵥ* (M3 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + M2)) ∨
        QCond (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) R11 R21 (c ᵥ* M3))
    (b3 b2 : Fin 12 → ZMod 3)
    (h3 : b3 ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0)
    (h2 : b2 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0)
    (hc : b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) +
      b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) = 0) :
    PairConcl A D b3 b2 := by
  set c : Fin k → ZMod 3 := b3 ᵥ* E3 + b2 ᵥ* E2 with hcdef
  have e3 : b3 = c ᵥ* M3 + (b3 ᵥ* R11 + b2 ᵥ* R21) := by
    have a1 : b3 = b3 ᵥ* (E3 * M3 + R11 +
      (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2)
        * G11 + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * G31) +
      b2 ᵥ* (E2 * M3 + R21 + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) * G21
      + (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * G31) := by
      rw [← h11, ← h21]; simp
    have hG : (b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) ᵥ* G31 +
        (b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3)))) ᵥ* G31 = 0 := by
      rw [← Matrix.add_vecMul, hc, Matrix.zero_vecMul]
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, h3, h2, Matrix.zero_vecMul, hcdef,
      Matrix.add_vecMul] at a1 ⊢
    rw [add_zero, add_zero] at a1
    have a2 : b3 = (b3 ᵥ* E3 ᵥ* M3 + b2 ᵥ* E2 ᵥ* M3 + (b3 ᵥ* R11 + b2 ᵥ* R21)) +
        (b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ᵥ* G31 +
          b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ* G31) :=
      Eq.trans a1 (by abel)
    rwa [hG, add_zero] at a2
  have e2 : b2 = c ᵥ* M2 + (b3 ᵥ* R12 + b2 ᵥ* R22) := by
    have a1 : b2 = b3 ᵥ* (E3 * M2 + R12 +
      (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2)
        * G12 + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * G32) +
      b2 ᵥ* (E2 * M2 + R22 + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) * G22
      + (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * G32) := by
      rw [← h12, ← h22]; simp
    have hG : (b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) ᵥ* G32 +
        (b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3)))) ᵥ* G32 = 0 := by
      rw [← Matrix.add_vecMul, hc, Matrix.zero_vecMul]
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, h3, h2, Matrix.zero_vecMul, hcdef,
      Matrix.add_vecMul] at a1 ⊢
    rw [add_zero, add_zero] at a1
    have a2 : b2 = (b3 ᵥ* E3 ᵥ* M2 + b2 ᵥ* E2 ᵥ* M2 + (b3 ᵥ* R12 + b2 ᵥ* R22)) +
        (b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ᵥ* G32 +
          b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ* G32) :=
      Eq.trans a1 (by abel)
    rwa [hG, add_zero] at a2
  clear_value c
  have hy : (b3 ᵥ* R11 + b2 ᵥ* R21) ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (b3 ᵥ* R12 + b2 ᵥ* R22) = (b3 ᵥ* W1 + b2 ᵥ* W2) ᵥ*
        (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    have t1 : b3 ᵥ* (R11 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + R12)
        = b3 ᵥ* (W1 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) := by
      rw [hW1]
    have t2 : b2 ᵥ* (R21 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + R22)
        = b2 ᵥ* (W2 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) := by
      rw [hW2]
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul] at t1 t2
    simp only [Matrix.add_vecMul]
    rw [← t1, ← t2]; abel
  have hb : b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      c ᵥ* (M3 * (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + M2) +
      (b3 ᵥ* W1 + b2 ᵥ* W2) ᵥ*
        (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    rw [← hy]
    calc b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3))
        = (c ᵥ* M2 + (b3 ᵥ* R12 + b2 ᵥ* R22)) +
          (c ᵥ* M3 + (b3 ᵥ* R11 + b2 ᵥ* R21)) ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
          rw [← e2, ← e3]
      _ = _ := by
          rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul c M3, Matrix.add_vecMul]; abel
  rcases htab c with hcov | hq
  · refine Or.inl ?_
    show CoverVec A D (b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    rw [hb]
    exact hcov.add_im _
  · obtain ⟨⟨hA, c11, c12, c21, c22⟩, hu, p1, p2⟩ := hq
    refine Or.inr ⟨hA, ?_⟩
    have e3' : cubeQ (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) b3 =
        cubeQ (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) (c ᵥ* M3 + (b3 ᵥ* R11 + b2 ᵥ* R21)) := by
      rw [← e3]
    rw [e3', cubeQ_eq, qsplit]
    rw [cubeQ_eq] at hu
    rw [hu]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, cross_vec _ _ _ b3 b3, cross_vec _ _ _ b3 b2,
      cross_vec _ _ _ b2 b3, cross_vec _ _ _ b2 b2, c11, c12, c21, c22, cross_u _ _ _ _ p1,
      cross_u _ _ _ _ p2]
    simp

/-! ### Data-level certificate -/

open CFSG.LeanEval.Ore.M3B.N3

/-- all data of a pair certificate (flat digit lists for matrices, words for group elements);
see `pairConcl_of_cert`. -/
structure PCertData where
  wA : List ℤ
  wD : List ℤ
  k : ℕ
  Al : List ℕ
  Dl : List ℕ
  Sl : List ℕ
  NL : List ℕ
  M3 : List ℕ
  M2 : List ℕ
  MB : List ℕ
  E3 : List ℕ
  E2 : List ℕ
  R11 : List ℕ
  R12 : List ℕ
  R21 : List ℕ
  R22 : List ℕ
  W1 : List ℕ
  W2 : List ℕ
  G11 : List ℕ
  G12 : List ℕ
  G21 : List ℕ
  G22 : List ℕ
  G31 : List ℕ
  G32 : List ℕ
  Twl : List (List ℤ)
  Tls : List (List ℕ)
  Tpl : List (List ℕ)
  CTl : List (List ℕ)
  Lls : List (List ℕ)
  Rrs : List (List ℕ)

/-- the table-independent part of the certificate -/
def PCertBase (d : PCertData) : Prop :=
  letterOk d.wA ∧ letterOk d.wD ∧
  cMat (mkM 12 12 d.Al) = Wc d.wA ∧ cMat (mkM 12 12 d.Dl) = Wc d.wD ∧
  mkM 12 12 d.Sl = mkM 12 12 d.Al * mkM 12 12 d.Dl ∧
  mkM 12 12 d.NL = mkM 12 12 d.Sl - 1 ∧
  mkM d.k 12 d.MB = mkM d.k 12 d.M3 * mkM 12 12 d.Dl + mkM d.k 12 d.M2 ∧
  (1 : Mat) = mkM 12 d.k d.E3 * mkM d.k 12 d.M3 + mkM 12 12 d.R11 +
      (1 + mkM 12 12 d.Al + mkM 12 12 d.Al ^ 2) * mkM 12 12 d.G11 +
      (mkM 12 12 d.Dl - 1) * mkM 12 12 d.G31 ∧
  (0 : Mat) = mkM 12 d.k d.E3 * mkM d.k 12 d.M2 + mkM 12 12 d.R12 +
      (1 + mkM 12 12 d.Al + mkM 12 12 d.Al ^ 2) * mkM 12 12 d.G12 +
      (mkM 12 12 d.Dl - 1) * mkM 12 12 d.G32 ∧
  (0 : Mat) = mkM 12 d.k d.E2 * mkM d.k 12 d.M3 + mkM 12 12 d.R21 +
      (mkM 12 12 d.Dl + 1) * mkM 12 12 d.G21 + (1 - mkM 12 12 d.Al) * mkM 12 12 d.G31 ∧
  (1 : Mat) = mkM 12 d.k d.E2 * mkM d.k 12 d.M2 + mkM 12 12 d.R22 +
      (mkM 12 12 d.Dl + 1) * mkM 12 12 d.G22 + (1 - mkM 12 12 d.Al) * mkM 12 12 d.G32 ∧
  mkM 12 12 d.R11 * mkM 12 12 d.Dl + mkM 12 12 d.R12 = mkM 12 12 d.W1 * mkM 12 12 d.NL ∧
  mkM 12 12 d.R21 * mkM 12 12 d.Dl + mkM 12 12 d.R22 = mkM 12 12 d.W2 * mkM 12 12 d.NL ∧
  d.Twl.length = d.Tls.length ∧ d.Tpl.length = d.Tls.length ∧ d.CTl.length = d.Tls.length ∧
  d.Lls.length = d.Tls.length ∧ d.Rrs.length = d.Tls.length ∧
  (∀ j < d.Tls.length, TOk d.Sl (d.Tls.getD j []) (d.Twl.getD j []) ∧
    mkM 12 12 (d.Tpl.getD j []) = mkM 12 12 (d.Tls.getD j []) + 1 ∧
    mkM d.k 12 (d.CTl.getD j []) = mkM d.k 12 d.MB * (mkM 12 12 (d.Tls.getD j []) - 1) ∧
    mkM 5 12 (d.Lls.getD j []) * (mkM 12 12 (d.Tls.getD j []) - 1) * mkM 12 5 (d.Rrs.getD j [])
      = 1) ∧
  QGlob (mkM 12 12 d.Al) (mkM 12 12 d.R11) (mkM 12 12 d.R21)

noncomputable instance (d : PCertData) : Decidable (PCertBase d) := by
  unfold PCertBase; infer_instance

/-- row `i` of the table: a cover `T_j` (with vector `v`), or (`j = #T`) the `q`-alternative. -/
def PCertRow (d : PCertData) (tab : List ℕ) (i : ℕ) : Prop :=
  (tab.getD i 0 / 3 ^ 12 < d.Tls.length ∧ TabRow d.k d.NL d.Tpl d.CTl (tab.getD i 0) i) ∨
  (tab.getD i 0 / 3 ^ 12 = d.Tls.length ∧
    QRow (mkM 12 12 d.Al) (mkM 12 12 d.R11) (mkM 12 12 d.R21)
      (cdig d.k i ᵥ* mkM d.k 12 d.M3))

noncomputable instance (d : PCertData) (tab : List ℕ) (i : ℕ) : Decidable (PCertRow d tab i) := by
  unfold PCertRow; infer_instance

/-- a rank-`≥ 5` witness gives `mfix T ≠ 8` -/
theorem mfix_ne_eight_of_witness (T : GL (Fin 12) (ZMod 3))
    (L : Matrix (Fin 5) (Fin 12) (ZMod 3)) (R : Matrix (Fin 12) (Fin 5) (ZMod 3))
    (h : L * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * R = 1) : mfix T ≠ 8 := by
  have h1 := mfix_add_rank T
  have h2 : 5 ≤ Matrix.rank ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    have a := Matrix.rank_mul_le_left (L * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) R
    have b := Matrix.rank_mul_le_right L ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)
    rw [h, Matrix.rank_one] at a
    simp only [Fintype.card_fin] at a
    omega
  omega

set_option maxHeartbeats 1000000 in
/-- **Soundness of the pair certificate.** -/
theorem pairConcl_of_cert (d : PCertData) (tab : List ℕ)
    (h1 : gen1 ∈ rhoH0.range) (h2 : gen2 ∈ rhoH0.range) (h3 : gen3 ∈ rhoH0.range)
    (hB : PCertBase d) (hrows : ∀ i < 3 ^ d.k, PCertRow d tab i)
    (b3 b2 : Fin 12 → ZMod 3)
    (hb3 : b3 ᵥ* (1 + ((Wg d.wA : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      ((Wg d.wA : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0)
    (hb2 : b2 ᵥ* (((Wg d.wD : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0)
    (hc : b3 ᵥ* (((Wg d.wD : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) +
      b2 ᵥ* (1 - ((Wg d.wA : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) = 0) :
    PairConcl (Wg d.wA) (Wg d.wD) b3 b2 := by
  obtain ⟨hwA, hwD, hAc, hDc, hSl, hNL, hMB, i11, i12, i21, i22, iW1, iW2, hl1, hl2, hl3, hl4, hl5,
    hT, hQ⟩ := hB
  have hA : ((Wg d.wA : GL (Fin 12) (ZMod 3)) : Mat) = mkM 12 12 d.Al :=
    cMat_inj (by rw [cMat_Wg _ hwA, hAc])
  have hD : ((Wg d.wD : GL (Fin 12) (ZMod 3)) : Mat) = mkM 12 12 d.Dl :=
    cMat_inj (by rw [cMat_Wg _ hwD, hDc])
  have hS : (((Wg d.wA * Wg d.wD : GL (Fin 12) (ZMod 3))) : Mat) = mkM 12 12 d.Sl := by
    rw [Units.val_mul, hA, hD, hSl]
  refine pairConcl_of_decomp (mkM d.k 12 d.M3) (mkM d.k 12 d.M2) (mkM 12 d.k d.E3)
    (mkM 12 d.k d.E2) (mkM 12 12 d.R11) (mkM 12 12 d.R12) (mkM 12 12 d.R21) (mkM 12 12 d.R22)
    (mkM 12 12 d.W1) (mkM 12 12 d.W2) (mkM 12 12 d.G11) (mkM 12 12 d.G12) (mkM 12 12 d.G21)
    (mkM 12 12 d.G22) (mkM 12 12 d.G31) (mkM 12 12 d.G32) ?_ ?_ ?_ ?_ ?_ ?_ ?_ b3 b2 hb3 hb2 hc
  · rw [hA, hD]; exact i11
  · rw [hA, hD]; exact i12
  · rw [hA, hD]; exact i21
  · rw [hA, hD]; exact i22
  · rw [hS, hD, ← hNL]; exact iW1
  · rw [hS, hD, ← hNL]; exact iW2
  · intro c
    obtain ⟨hlt, hdc⟩ := enc_spec d.k c
    rcases hrows _ hlt with ⟨hj, hv1, hv2⟩ | ⟨hj, hq⟩
    · left
      rw [hdc] at hv2
      set j := tab.getD (enc d.k c) 0 / 3 ^ 12 with hjdef
      obtain ⟨⟨hlw, hcT, hT2, hT1, hTR⟩, hTp, hCT, hLR⟩ := hT j hj
      have hTg : ((Wg (d.Twl.getD j []) : GL (Fin 12) (ZMod 3)) : Mat) =
          mkM 12 12 (d.Tls.getD j []) := cMat_inj (by rw [cMat_Wg _ hlw, hcT])
      refine ⟨Wg (d.Twl.getD j []), Wg_mem _ h1 h2 h3 _, ?_, ?_, ?_, ?_,
        N3.vecOf (tab.getD (enc d.k c) 0 % 3 ^ 12), ?_, ?_⟩
      · apply Units.ext; rw [Units.val_mul, hTg, hT2, Units.val_one]
      · intro e; apply hT1; rw [← hTg, e, Units.val_one]
      · apply mfix_ne_eight_of_witness _ (mkM 5 12 (d.Lls.getD j [])) (mkM 12 5 (d.Rrs.getD j []))
        rw [hTg]; exact hLR
      · have e1 := Units.val_mul (Wg (d.Twl.getD j [])) (Wg d.wA * Wg d.wD)
        have e2 := Units.val_mul (Wg d.wA * Wg d.wD) (Wg (d.Twl.getD j []))
        apply Units.ext; rw [e1, e2, hTg, hS, hTR]
      · rw [hTg, ← hTp]; exact hv1
      · rw [hTg, hS, hD, ← hMB, Matrix.vecMul_vecMul, ← hCT, ← hNL]; exact hv2
    · right
      rw [hdc] at hq
      rw [hA]
      exact ⟨hQ, hq⟩

end CFSG.LeanEval.Ore.M
