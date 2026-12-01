module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7ExceptionalFinite
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

@[expose] public section

namespace Submission.FrickePairConjugacy

open Matrix
open Submission.Section7TraceNormalization
open Submission.Section7ExceptionalFinite

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

def pairFamily {K : Type u} [Field K] (A B : SL2 K) :
    Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![1, (A : Matrix (Fin 2) (Fin 2) K),
    (B : Matrix (Fin 2) (Fin 2) K),
    (A : Matrix (Fin 2) (Fin 2) K) * B]

lemma pair_relations {K : Type u} [Field K]
    (A B : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1) :
    let a : Matrix (Fin 2) (Fin 2) K := A
    let b : Matrix (Fin 2) (Fin 2) K := B
    a * a = a - 1 ∧ b * b = -1 ∧ b * a = b - 1 - a * b := by
  dsimp only
  have ha := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
    (A : Matrix (Fin 2) (Fin 2) K) A.2
  have hb := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
    (B : Matrix (Fin 2) (Fin 2) K) B.2
  change (A : Matrix (Fin 2) (Fin 2) K).trace = 1 at htA
  change (B : Matrix (Fin 2) (Fin 2) K).trace = 0 at htB
  change ((A : Matrix (Fin 2) (Fin 2) K) * B).trace = -1 at htAB
  rw [htA] at ha
  rw [htB] at hb
  have hanti := Submission.Section7ExceptionalFinite.fin_two_anticommutator
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin 2) K)
  rw [htA, htB, htAB] at hanti
  constructor
  · simpa only [pow_two, one_smul] using ha
  constructor
  · simpa only [pow_two, zero_smul, zero_sub] using hb
  · have hanti' :
        (A : Matrix (Fin 2) (Fin 2) K) * B + B * A =
          B - 1 := by
      norm_num at hanti
      simpa only [sub_eq_add_neg] using hanti
    calc
      (B : Matrix (Fin 2) (Fin 2) K) * A =
          ((A : Matrix (Fin 2) (Fin 2) K) * B + B * A) - A * B := by
            noncomm_ring
      _ = B - 1 - A * B := by rw [hanti']

lemma pairFamily_linearIndependent {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1) :
    LinearIndependent K (pairFamily A B) := by
  let a : Matrix (Fin 2) (Fin 2) K := A
  let b : Matrix (Fin 2) (Fin 2) K := B
  obtain ⟨ha, hb, hba⟩ := pair_relations A B htA htB htAB
  rw [Fintype.linearIndependent_iff]
  intro g h i
  simp only [Fin.sum_univ_four] at h
  simp [pairFamily] at h
  have h0 := congrArg Matrix.trace h
  have h1 := congrArg (fun X => (a * X).trace) h
  have h2 := congrArg (fun X => (b * X).trace) h
  have h3 := congrArg (fun X => (a * b * X).trace) h
  change a.trace = 1 at htA
  change b.trace = 0 at htB
  change (a * b).trace = -1 at htAB
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) K).trace = 2 := by simp
  have htrA2 : (a * a).trace = -1 := by
    rw [ha, Matrix.trace_sub, htA]
    norm_num
  have htrB2 : (b * b).trace = -2 := by
    rw [hb, Matrix.trace_neg]
    norm_num
  have htrABA : (a * b * a).trace = -1 := by
    calc
      (a * b * a).trace = (a * a * b).trace :=
        Matrix.trace_mul_cycle a b a
      _ = ((a - 1) * b).trace := by rw [ha]
      _ = -1 := by
        rw [sub_mul, one_mul, Matrix.trace_sub, htAB, htB]
        norm_num
  have htrBAB : (b * a * b).trace = -1 := by
    calc
      (b * a * b).trace = (b * b * a).trace :=
        Matrix.trace_mul_cycle b a b
      _ = (-1 * a).trace := by rw [hb]
      _ = -1 := by
        rw [neg_mul, one_mul, Matrix.trace_neg, htA]
  have htrAAB : (a * (a * b)).trace = -1 := by
    calc
      (a * (a * b)).trace = ((a * a) * b).trace := by rw [mul_assoc]
      _ = ((a - 1) * b).trace := by rw [ha]
      _ = -1 := by
        rw [sub_mul, one_mul, Matrix.trace_sub, htAB, htB]
        norm_num
  have htrABB : (a * b * b).trace = -1 := by
    calc
      (a * b * b).trace = (a * (b * b)).trace := by rw [mul_assoc]
      _ = (a * (-1)).trace := by rw [hb]
      _ = -1 := by rw [mul_neg, mul_one, Matrix.trace_neg, htA]
  have htrAB2 : (a * b * (a * b)).trace = -1 := by
    have hab2 := Submission.FrickeTrace.sq_eq_trace_smul_sub_one
      (((A * B : SL2 K) : Matrix (Fin 2) (Fin 2) K)) (A * B).2
    change (a * b) ^ 2 = (a * b).trace • (a * b) - 1 at hab2
    rw [htAB] at hab2
    rw [show a * b * (a * b) = (a * b) ^ 2 by simp [pow_two], hab2,
      Matrix.trace_sub, Matrix.trace_smul, htAB]
    norm_num
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_zero] at h0
  simp only [mul_add, Matrix.mul_smul, mul_one, mul_zero,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_zero] at h1 h2 h3
  rw [htr1, htA, htB, htAB] at h0
  change g 0 * a.trace + g 1 * (a * a).trace +
    g 2 * (a * b).trace + g 3 * (a * (a * b)).trace = 0 at h1
  change g 0 * b.trace + g 1 * (b * a).trace +
    g 2 * (b * b).trace + g 3 * (b * (a * b)).trace = 0 at h2
  change g 0 * (a * b).trace + g 1 * (a * b * a).trace +
    g 2 * (a * b * b).trace + g 3 * (a * b * (a * b)).trace = 0 at h3
  rw [htA, htrA2, htAB, htrAAB] at h1
  rw [htB, Matrix.trace_mul_comm b a, htAB, htrB2,
    show (b * (a * b)).trace = (b * a * b).trace by rw [← mul_assoc],
    htrBAB] at h2
  rw [htAB, htrABA, htrABB, htrAB2] at h3
  fin_cases i
  · change g 0 = 0
    linear_combination (2 : K)⁻¹ * h1 - (2 : K)⁻¹ * h3
  · change g 1 = 0
    linear_combination (2 : K)⁻¹ * h0 - h1 + (2 : K)⁻¹ * h2
  · change g 2 = 0
    linear_combination (2 : K)⁻¹ * h1 - h2 + (2 : K)⁻¹ * h3
  · change g 3 = 0
    linear_combination -(2 : K)⁻¹ * h0 + (2 : K)⁻¹ * h2 - h3

noncomputable def pairBasis {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1) :
    Module.Basis (Fin 4) K (Matrix (Fin 2) (Fin 2) K) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (pairFamily A B) (pairFamily_linearIndependent A B htA htB htAB) (by
      rw [Module.finrank_matrix]
      simp)

@[simp] lemma pairBasis_apply {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1) (i : Fin 4) :
    pairBasis A B htA htB htAB i = pairFamily A B i := by
  apply congrFun
  exact coe_basisOfLinearIndependentOfCardEqFinrank'
    (pairFamily A B) (pairFamily_linearIndependent A B htA htB htAB) (by
      rw [Module.finrank_matrix]
      simp)

/-- The four trace pairings against `1,A,B,AB` separate all matrices for a
normalized Fricke pair. -/
lemma eq_zero_of_pair_traces {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (X : Matrix (Fin 2) (Fin 2) K)
    (h0 : X.trace = 0)
    (hA : ((A : Matrix (Fin 2) (Fin 2) K) * X).trace = 0)
    (hB : ((B : Matrix (Fin 2) (Fin 2) K) * X).trace = 0)
    (hAB : (((A : Matrix (Fin 2) (Fin 2) K) * B) * X).trace = 0) :
    X = 0 := by
  let b := pairBasis A B htA htB htAB
  let f : Matrix (Fin 2) (Fin 2) K →ₗ[K] K :=
    Matrix.traceLinearMap (Fin 2) K K ∘ₗ LinearMap.mulRight K X
  have hf : f = 0 := by
    apply b.ext
    intro i
    fin_cases i
    · simpa [f, b, pairFamily] using h0
    · simpa [f, b, pairFamily] using hA
    · simpa [f, b, pairFamily] using hB
    · simpa [f, b, pairFamily] using hAB
  ext i j
  have hij := LinearMap.congr_fun hf (Matrix.single j i (1 : K))
  simpa [f, Matrix.trace_single_mul] using hij

noncomputable def pairLinearEquiv {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1) :
    Matrix (Fin 2) (Fin 2) K ≃ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  (pairBasis A B htA htB htAB).equiv
    (pairBasis A' B' htA' htB' htAB') (Equiv.refl (Fin 4))

@[simp] lemma pairLinearEquiv_pairFamily
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1) (i : Fin 4) :
    pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB'
        (pairFamily A B i) = pairFamily A' B' i := by
  let b := pairBasis A B htA htB htAB
  let b' := pairBasis A' B' htA' htB' htAB'
  change (b.equiv b' (Equiv.refl (Fin 4))) (pairFamily A B i) =
    pairFamily A' B' i
  rw [← pairBasis_apply A B htA htB htAB i,
    ← pairBasis_apply A' B' htA' htB' htAB' i]
  exact Module.Basis.equiv_apply b i b' (Equiv.refl (Fin 4))

lemma pairLinearEquiv_mul
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1)
    (X Y : Matrix (Fin 2) (Fin 2) K) :
    pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB' (X * Y) =
      pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB' X *
        pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB' Y := by
  let a : Matrix (Fin 2) (Fin 2) K := A
  let b : Matrix (Fin 2) (Fin 2) K := B
  let a' : Matrix (Fin 2) (Fin 2) K := A'
  let b' : Matrix (Fin 2) (Fin 2) K := B'
  let L := pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB'
  obtain ⟨ha, hb, hba⟩ := pair_relations A B htA htB htAB
  obtain ⟨ha', hb', hba'⟩ := pair_relations A' B' htA' htB' htAB'
  have hL (i : Fin 4) : L (pairFamily A B i) = pairFamily A' B' i :=
    pairLinearEquiv_pairFamily A B A' B' htA htB htAB htA' htB' htAB' i
  have hL1 : L 1 = 1 := by simpa [pairFamily] using hL 0
  have hLa : L a = a' := by simpa [pairFamily, a, a'] using hL 1
  have hLb : L b = b' := by simpa [pairFamily, b, b'] using hL 2
  have hLab : L (a * b) = a' * b' := by
    simpa [pairFamily, a, b, a', b'] using hL 3
  have h13 : a * (a * b) = a * b - b := by
    calc
      a * (a * b) = (a * a) * b := by rw [mul_assoc]
      _ = (a - 1) * b := by rw [ha]
      _ = a * b - b := by rw [sub_mul, one_mul]
  have h13' : a' * (a' * b') = a' * b' - b' := by
    calc
      a' * (a' * b') = (a' * a') * b' := by rw [mul_assoc]
      _ = (a' - 1) * b' := by rw [ha']
      _ = a' * b' - b' := by rw [sub_mul, one_mul]
  have h23 : b * (a * b) = a - b - 1 := by
    calc
      b * (a * b) = (b * a) * b := by rw [mul_assoc]
      _ = (b - 1 - a * b) * b := by rw [hba]
      _ = a - b - 1 := by
        rw [sub_mul, sub_mul, one_mul, hb, mul_assoc, hb, mul_neg, mul_one]
        noncomm_ring
  have h23' : b' * (a' * b') = a' - b' - 1 := by
    calc
      b' * (a' * b') = (b' * a') * b' := by rw [mul_assoc]
      _ = (b' - 1 - a' * b') * b' := by rw [hba']
      _ = a' - b' - 1 := by
        rw [sub_mul, sub_mul, one_mul, hb', mul_assoc, hb', mul_neg, mul_one]
        noncomm_ring
  have h31 : a * b * a = b - a := by
    calc
      a * b * a = a * (b * a) := by rw [mul_assoc]
      _ = a * (b - 1 - a * b) := by rw [hba]
      _ = b - a := by
        rw [mul_sub, mul_sub, mul_one, h13]
        noncomm_ring
  have h31' : a' * b' * a' = b' - a' := by
    calc
      a' * b' * a' = a' * (b' * a') := by rw [mul_assoc]
      _ = a' * (b' - 1 - a' * b') := by rw [hba']
      _ = b' - a' := by
        rw [mul_sub, mul_sub, mul_one, h13']
        noncomm_ring
  have h32 : a * b * b = -a := by
    calc
      a * b * b = a * (b * b) := by rw [mul_assoc]
      _ = a * (-1) := by rw [hb]
      _ = -a := by rw [mul_neg, mul_one]
  have h32' : a' * b' * b' = -a' := by
    calc
      a' * b' * b' = a' * (b' * b') := by rw [mul_assoc]
      _ = a' * (-1) := by rw [hb']
      _ = -a' := by rw [mul_neg, mul_one]
  have h33 : a * b * (a * b) = -(a * b) - 1 := by
    calc
      a * b * (a * b) = (a * b * a) * b :=
        (mul_assoc (a * b) a b).symm
      _ = (b - a) * b := by rw [h31]
      _ = -(a * b) - 1 := by
        rw [sub_mul, hb]
        noncomm_ring
  have h33' : a' * b' * (a' * b') = -(a' * b') - 1 := by
    calc
      a' * b' * (a' * b') = (a' * b' * a') * b' :=
        (mul_assoc (a' * b') a' b').symm
      _ = (b' - a') * b' := by rw [h31']
      _ = -(a' * b') - 1 := by
        rw [sub_mul, hb']
        noncomm_ring
  have hbasic (i j : Fin 4) :
      L (pairFamily A B i * pairFamily A B j) =
        pairFamily A' B' i * pairFamily A' B' j := by
    fin_cases i <;> fin_cases j
    · simpa [pairFamily] using hL1
    · simpa [pairFamily] using hLa
    · simpa [pairFamily] using hLb
    · simpa [pairFamily] using hLab
    · simpa [pairFamily] using hLa
    · change L (a * a) = a' * a'
      rw [ha, ha', map_sub, hLa, hL1]
    · simpa [pairFamily] using hLab
    · change L (a * (a * b)) = a' * (a' * b')
      rw [h13, h13', map_sub, hLab, hLb]
    · simpa [pairFamily] using hLb
    · change L (b * a) = b' * a'
      rw [hba, hba', map_sub, map_sub, hLb, hL1, hLab]
    · change L (b * b) = b' * b'
      rw [hb, hb', map_neg, hL1]
    · change L (b * (a * b)) = b' * (a' * b')
      rw [h23, h23', map_sub, map_sub, hLa, hLb, hL1]
    · simpa [pairFamily] using hLab
    · change L (a * b * a) = a' * b' * a'
      rw [h31, h31', map_sub, hLb, hLa]
    · change L (a * b * b) = a' * b' * b'
      rw [h32, h32', map_neg, hLa]
    · change L (a * b * (a * b)) = a' * b' * (a' * b')
      rw [h33, h33', map_sub, map_neg, hLab, hL1]
  let F : Matrix (Fin 2) (Fin 2) K →ₗ[K]
      Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun Z => L.toLinearMap ∘ₗ LinearMap.mulLeft K Z
      map_add' := by
        intro Z W
        ext T
        simp [add_mul]
      map_smul' := by
        intro c Z
        ext T
        simp }
  let G : Matrix (Fin 2) (Fin 2) K →ₗ[K]
      Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun Z => LinearMap.mulLeft K (L Z) ∘ₗ L.toLinearMap
      map_add' := by
        intro Z W
        ext T
        simp [add_mul]
      map_smul' := by
        intro c Z
        ext T
        simp }
  have hFG : F = G := by
    apply (pairBasis A B htA htB htAB).ext
    intro i
    apply (pairBasis A B htA htB htAB).ext
    intro j
    have hij := hbasic i j
    rw [← hL i, ← hL j] at hij
    simpa [F, G] using hij
  have hXY := LinearMap.congr_fun (LinearMap.congr_fun hFG X) Y
  simpa [F, G, L] using hXY

lemma pairLinearEquiv_one
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1) :
    pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB' 1 = 1 := by
  simpa [pairFamily] using
    pairLinearEquiv_pairFamily A B A' B' htA htB htAB htA' htB' htAB' 0

/-- The normalized trace basis identifies any two normalized Fricke pairs
as matrix algebras, not merely as vector spaces. -/
noncomputable def pairAlgEquiv
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1) :
    Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  AlgEquiv.ofLinearEquiv
    (pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB')
    (pairLinearEquiv_one A B A' B' htA htB htAB htA' htB' htAB')
    (pairLinearEquiv_mul A B A' B' htA htB htAB htA' htB' htAB')

@[simp] lemma pairAlgEquiv_apply
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1)
    (X : Matrix (Fin 2) (Fin 2) K) :
    pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB' X =
      pairLinearEquiv A B A' B' htA htB htAB htA' htB' htAB' X := by
  exact AlgEquiv.ofLinearEquiv_apply _ _ _ X

@[simp] lemma pairAlgEquiv_pairFamily
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1) (i : Fin 4) :
    pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB'
        (pairFamily A B i) = pairFamily A' B' i := by
  rw [pairAlgEquiv_apply]
  exact pairLinearEquiv_pairFamily
    A B A' B' htA htB htAB htA' htB' htAB' i

lemma pairAlgEquiv_trace
    {K : Type u} [Field K] [CharZero K]
    (A B A' B' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1)
    (X : Matrix (Fin 2) (Fin 2) K) :
    (pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB' X).trace =
      X.trace := by
  exact Matrix.trace_map
    (pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB') X

/-- Once the first two members of two normalized triples are identified, the
four remaining trace coordinates determine the third matrix. -/
lemma pairAlgEquiv_map_third_of_trace_coordinates
    {K : Type u} [Field K] [CharZero K]
    (A B C A' B' C' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1)
    (htC : slTrace C = slTrace C')
    (htAC : slTrace (A * C) = slTrace (A' * C'))
    (htBC : slTrace (B * C) = slTrace (B' * C'))
    (htABC : slTrace (A * B * C) = slTrace (A' * B' * C')) :
    pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB'
        (C : Matrix (Fin 2) (Fin 2) K) =
      (C' : Matrix (Fin 2) (Fin 2) K) := by
  let E := pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB'
  have hEA : E (A : Matrix (Fin 2) (Fin 2) K) = A' := by
    simpa [E, pairFamily] using
      pairAlgEquiv_pairFamily A B A' B'
        htA htB htAB htA' htB' htAB' 1
  have hEB : E (B : Matrix (Fin 2) (Fin 2) K) = B' := by
    simpa [E, pairFamily] using
      pairAlgEquiv_pairFamily A B A' B'
        htA htB htAB htA' htB' htAB' 2
  have hEAB : E ((A : Matrix (Fin 2) (Fin 2) K) * B) =
      (A' : Matrix (Fin 2) (Fin 2) K) * B' := by
    simpa [E, pairFamily] using
      pairAlgEquiv_pairFamily A B A' B'
        htA htB htAB htA' htB' htAB' 3
  have h0 :
      (E (C : Matrix (Fin 2) (Fin 2) K) - C').trace = 0 := by
    rw [Matrix.trace_sub]
    change
      (pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB'
        (C : Matrix (Fin 2) (Fin 2) K)).trace -
          (C' : Matrix (Fin 2) (Fin 2) K).trace = 0
    rw [pairAlgEquiv_trace]
    exact sub_eq_zero.mpr htC
  have hAtr :
      ((A' : Matrix (Fin 2) (Fin 2) K) * E C).trace =
        ((A : Matrix (Fin 2) (Fin 2) K) * C).trace := by
    calc
      ((A' : Matrix (Fin 2) (Fin 2) K) * E C).trace =
          (E (A : Matrix (Fin 2) (Fin 2) K) * E C).trace := by rw [hEA]
      _ = (E ((A : Matrix (Fin 2) (Fin 2) K) * C)).trace :=
        congrArg Matrix.trace (E.map_mul _ _).symm
      _ = ((A : Matrix (Fin 2) (Fin 2) K) * C).trace :=
        Matrix.trace_map E _
  have hA0 :
      ((A' : Matrix (Fin 2) (Fin 2) K) *
        (E (C : Matrix (Fin 2) (Fin 2) K) - C')).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, hAtr]
    exact sub_eq_zero.mpr htAC
  have hBtr :
      ((B' : Matrix (Fin 2) (Fin 2) K) * E C).trace =
        ((B : Matrix (Fin 2) (Fin 2) K) * C).trace := by
    calc
      ((B' : Matrix (Fin 2) (Fin 2) K) * E C).trace =
          (E (B : Matrix (Fin 2) (Fin 2) K) * E C).trace := by rw [hEB]
      _ = (E ((B : Matrix (Fin 2) (Fin 2) K) * C)).trace :=
        congrArg Matrix.trace (E.map_mul _ _).symm
      _ = ((B : Matrix (Fin 2) (Fin 2) K) * C).trace :=
        Matrix.trace_map E _
  have hB0 :
      ((B' : Matrix (Fin 2) (Fin 2) K) *
        (E (C : Matrix (Fin 2) (Fin 2) K) - C')).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, hBtr]
    exact sub_eq_zero.mpr htBC
  have hABtr :
      (((A' : Matrix (Fin 2) (Fin 2) K) * B') * E C).trace =
        (((A : Matrix (Fin 2) (Fin 2) K) * B) * C).trace := by
    calc
      (((A' : Matrix (Fin 2) (Fin 2) K) * B') * E C).trace =
          (E ((A : Matrix (Fin 2) (Fin 2) K) * B) * E C).trace := by rw [hEAB]
      _ = (E (((A : Matrix (Fin 2) (Fin 2) K) * B) * C)).trace :=
        congrArg Matrix.trace (E.map_mul _ _).symm
      _ = (((A : Matrix (Fin 2) (Fin 2) K) * B) * C).trace :=
        Matrix.trace_map E _
  have hAB0 :
      ((((A' : Matrix (Fin 2) (Fin 2) K) * B') *
        (E (C : Matrix (Fin 2) (Fin 2) K) - C')).trace) = 0 := by
    rw [mul_sub, Matrix.trace_sub, hABtr]
    exact sub_eq_zero.mpr htABC
  have hz : E (C : Matrix (Fin 2) (Fin 2) K) - C' = 0 :=
    eq_zero_of_pair_traces A' B' htA' htB' htAB'
      (E (C : Matrix (Fin 2) (Fin 2) K) - C') h0 hA0 hB0 hAB0
  exact sub_eq_zero.mp hz


/-- Skolem--Noether for full two-by-two matrix algebras, transported through
the standard matrix/endormorphism algebra equivalence. -/
theorem matrixAlgEquiv_inner
    {K : Type u} [Field K]
    (E : Matrix (Fin 2) (Fin 2) K ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K) :
    ∃ T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      ∀ X : Matrix (Fin 2) (Fin 2) K,
        Matrix.toLinAlgEquiv' (E X) =
          (LinearEquiv.conjAlgEquiv K T) (Matrix.toLinAlgEquiv' X) := by
  let Q : Matrix (Fin 2) (Fin 2) K ≃ₐ[K]
      Module.End K (Fin 2 → K) := Matrix.toLinAlgEquiv'
  let F : Module.End K (Fin 2 → K) ≃ₐ[K]
      Module.End K (Fin 2 → K) := Q.symm.trans (E.trans Q)
  obtain ⟨T, hT⟩ := F.eq_linearEquivConjAlgEquiv
  refine ⟨T, ?_⟩
  intro X
  have h := congrArg
    (fun f : Module.End K (Fin 2 → K) ≃ₐ[K] Module.End K (Fin 2 → K) =>
      f (Q X)) hT
  simpa [F, Q] using h

/-- Equal trace coordinates for two normalized Fricke triples are induced by
one simultaneous change of basis on the underlying two-dimensional module. -/
theorem exists_linearEquiv_conjugating_normalized_triples
    {K : Type u} [Field K] [CharZero K]
    (A B C A' B' C' : SL2 K)
    (htA : slTrace A = 1) (htB : slTrace B = 0)
    (htAB : slTrace (A * B) = -1)
    (htA' : slTrace A' = 1) (htB' : slTrace B' = 0)
    (htAB' : slTrace (A' * B') = -1)
    (htC : slTrace C = slTrace C')
    (htAC : slTrace (A * C) = slTrace (A' * C'))
    (htBC : slTrace (B * C) = slTrace (B' * C'))
    (htABC : slTrace (A * B * C) = slTrace (A' * B' * C')) :
    ∃ T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (A : Matrix (Fin 2) (Fin 2) K)) =
        Matrix.toLinAlgEquiv' (A' : Matrix (Fin 2) (Fin 2) K) ∧
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (B : Matrix (Fin 2) (Fin 2) K)) =
        Matrix.toLinAlgEquiv' (B' : Matrix (Fin 2) (Fin 2) K) ∧
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (C : Matrix (Fin 2) (Fin 2) K)) =
        Matrix.toLinAlgEquiv' (C' : Matrix (Fin 2) (Fin 2) K) := by
  let E := pairAlgEquiv A B A' B' htA htB htAB htA' htB' htAB'
  have hEA : E (A : Matrix (Fin 2) (Fin 2) K) = A' := by
    simpa [E, pairFamily] using
      pairAlgEquiv_pairFamily A B A' B'
        htA htB htAB htA' htB' htAB' 1
  have hEB : E (B : Matrix (Fin 2) (Fin 2) K) = B' := by
    simpa [E, pairFamily] using
      pairAlgEquiv_pairFamily A B A' B'
        htA htB htAB htA' htB' htAB' 2
  have hEC : E (C : Matrix (Fin 2) (Fin 2) K) = C' :=
    pairAlgEquiv_map_third_of_trace_coordinates
      A B C A' B' C' htA htB htAB htA' htB' htAB'
      htC htAC htBC htABC
  obtain ⟨T, hT⟩ := matrixAlgEquiv_inner E
  refine ⟨T, ?_, ?_, ?_⟩
  · calc
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (A : Matrix (Fin 2) (Fin 2) K)) =
          Matrix.toLinAlgEquiv' (E (A : Matrix (Fin 2) (Fin 2) K)) :=
        (hT _).symm
      _ = Matrix.toLinAlgEquiv'
          (A' : Matrix (Fin 2) (Fin 2) K) := by rw [hEA]
  · calc
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (B : Matrix (Fin 2) (Fin 2) K)) =
          Matrix.toLinAlgEquiv' (E (B : Matrix (Fin 2) (Fin 2) K)) :=
        (hT _).symm
      _ = Matrix.toLinAlgEquiv'
          (B' : Matrix (Fin 2) (Fin 2) K) := by rw [hEB]
  · calc
      (LinearEquiv.conjAlgEquiv K T)
          (Matrix.toLinAlgEquiv'
            (C : Matrix (Fin 2) (Fin 2) K)) =
          Matrix.toLinAlgEquiv' (E (C : Matrix (Fin 2) (Fin 2) K)) :=
        (hT _).symm
      _ = Matrix.toLinAlgEquiv'
          (C' : Matrix (Fin 2) (Fin 2) K) := by rw [hEC]


end

end Submission.FrickePairConjugacy
