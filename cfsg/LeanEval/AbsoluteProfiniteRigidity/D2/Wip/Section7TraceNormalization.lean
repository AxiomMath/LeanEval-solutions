module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FrickeTrace

@[expose] public section

namespace Submission.Section7TraceNormalization

open Matrix

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

def slTrace {K : Type u} [CommRing K] (A : SL2 K) : K :=
  (A : Matrix (Fin 2) (Fin 2) K).trace

@[simp] theorem slTrace_neg {K : Type u} [CommRing K]
    (A : SL2 K) : slTrace (-A) = -slTrace A := by
  change ((-A : SL2 K) : Matrix (Fin 2) (Fin 2) K).trace =
    -(A : Matrix (Fin 2) (Fin 2) K).trace
  rw [Matrix.SpecialLinearGroup.coe_neg]
  simp

def IsScalar {K : Type u} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ r : K, A = Matrix.scalar (Fin 2) r

lemma fin_two_cayley_hamilton {K : Type u} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    A ^ 2 = A.trace • A - Matrix.scalar (Fin 2) A.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

lemma fin_two_cube_of_det_one {K : Type u} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1) :
    A ^ 3 = (A.trace ^ 2 - 1) • A - Matrix.scalar (Fin 2) A.trace := by
  calc
    A ^ 3 = A ^ 2 * A := by rw [pow_succ]
    _ = (A.trace • A - Matrix.scalar (Fin 2) A.det) * A := by
      rw [fin_two_cayley_hamilton]
    _ = A.trace • A ^ 2 - A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Matrix.scalar_apply, hdet] <;> ring
    _ = A.trace •
        (A.trace • A - Matrix.scalar (Fin 2) 1) - A := by
      rw [fin_two_cayley_hamilton, hdet]
    _ = (A.trace ^ 2 - 1) • A - Matrix.scalar (Fin 2) A.trace := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.scalar_apply] <;> ring

lemma isScalar_of_smul_eq_scalar {K : Type u} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} {c r : K} (hc : c ≠ 0)
    (h : c • A = Matrix.scalar (Fin 2) r) : IsScalar A := by
  refine ⟨c⁻¹ * r, ?_⟩
  calc
    A = c⁻¹ • (c • A) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • Matrix.scalar (Fin 2) r := by rw [h]
    _ = Matrix.scalar (Fin 2) (c⁻¹ * r) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- A non-scalar determinant-one matrix whose square is scalar has trace
zero. -/
theorem trace_eq_zero_of_sq_isScalar {K : Type u} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1)
    (hnscalar : ¬ IsScalar A) (hsq : IsScalar (A ^ 2)) :
    A.trace = 0 := by
  obtain ⟨r, hr⟩ := hsq
  by_contra ht
  apply hnscalar
  apply isScalar_of_smul_eq_scalar ht
  calc
    A.trace • A = A ^ 2 + Matrix.scalar (Fin 2) A.det := by
      rw [fin_two_cayley_hamilton]
      abel
    _ = Matrix.scalar (Fin 2) r + Matrix.scalar (Fin 2) 1 := by
      rw [hr, hdet]
    _ = Matrix.scalar (Fin 2) (r + 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- A non-scalar determinant-one matrix whose cube is scalar has trace
squared equal to one. -/
theorem trace_sq_eq_one_of_cube_isScalar {K : Type u} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1)
    (hnscalar : ¬ IsScalar A) (hcube : IsScalar (A ^ 3)) :
    A.trace ^ 2 = 1 := by
  obtain ⟨r, hr⟩ := hcube
  by_contra ht
  have hc : A.trace ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  apply hnscalar
  apply isScalar_of_smul_eq_scalar hc
  calc
    (A.trace ^ 2 - 1) • A =
        A ^ 3 + Matrix.scalar (Fin 2) A.trace := by
      rw [fin_two_cube_of_det_one A hdet]
      abel
    _ = Matrix.scalar (Fin 2) r + Matrix.scalar (Fin 2) A.trace := by
      rw [hr]
    _ = Matrix.scalar (Fin 2) (r + A.trace) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

theorem trace_eq_one_or_neg_one_of_cube_isScalar
    {K : Type u} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1)
    (hnscalar : ¬ IsScalar A) (hcube : IsScalar (A ^ 3)) :
    A.trace = 1 ∨ A.trace = -1 := by
  have hsq := trace_sq_eq_one_of_cube_isScalar A hdet hnscalar hcube
  have hfactor : (A.trace - 1) * (A.trace + 1) = 0 := by
    calc
      (A.trace - 1) * (A.trace + 1) = A.trace ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfactor with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

def ProjectivelyNontrivial {K : Type u} [CommRing K] (A : SL2 K) : Prop :=
  ¬ IsScalar (A : Matrix (Fin 2) (Fin 2) K)

def ProjectivePowerScalar {K : Type u} [CommRing K]
    (A : SL2 K) (n : ℕ) : Prop :=
  IsScalar ((A ^ n : SL2 K) : Matrix (Fin 2) (Fin 2) K)

theorem trace_zero_of_projectiveSquare
    {K : Type u} [Field K] (A : SL2 K)
    (hn : ProjectivelyNontrivial A) (hsq : ProjectivePowerScalar A 2) :
    slTrace A = 0 := by
  apply trace_eq_zero_of_sq_isScalar (A : Matrix (Fin 2) (Fin 2) K) A.2 hn
  simpa only [ProjectivePowerScalar,
    Matrix.SpecialLinearGroup.coe_pow] using hsq

theorem trace_sign_of_projectiveCube
    {K : Type u} [Field K] (A : SL2 K)
    (hn : ProjectivelyNontrivial A) (hcube : ProjectivePowerScalar A 3) :
    slTrace A = 1 ∨ slTrace A = -1 := by
  apply trace_eq_one_or_neg_one_of_cube_isScalar
    (A : Matrix (Fin 2) (Fin 2) K) A.2 hn
  simpa only [ProjectivePowerScalar,
    Matrix.SpecialLinearGroup.coe_pow] using hcube

/-- The six projective relators, together with the nontriviality of the six
elements to which they apply.  Zariski density rules out each collapse. -/
structure ProjectiveRelatorCertificate {K : Type u} [Field K]
    (A B C : SL2 K) : Prop where
  xNontrivial : ProjectivelyNontrivial A
  yNontrivial : ProjectivelyNontrivial B
  zNontrivial : ProjectivelyNontrivial C
  yxNontrivial : ProjectivelyNontrivial (B * A⁻¹)
  zxNontrivial : ProjectivelyNontrivial (C * A⁻¹)
  yzNontrivial : ProjectivelyNontrivial (B * C)
  xCube : ProjectivePowerScalar A 3
  ySquare : ProjectivePowerScalar B 2
  zSquare : ProjectivePowerScalar C 2
  yxCube : ProjectivePowerScalar (B * A⁻¹) 3
  zxCube : ProjectivePowerScalar (C * A⁻¹) 3
  yzCube : ProjectivePowerScalar (B * C) 3

/-- The raw traces forced by the six nontrivial projective relators. -/
theorem projectiveRelators_trace_constraints
    {K : Type u} [Field K] (A B C : SL2 K)
    (h : ProjectiveRelatorCertificate A B C) :
    (slTrace A = 1 ∨ slTrace A = -1) ∧
      slTrace B = 0 ∧ slTrace C = 0 ∧
      (slTrace (B * A⁻¹) = 1 ∨ slTrace (B * A⁻¹) = -1) ∧
      (slTrace (C * A⁻¹) = 1 ∨ slTrace (C * A⁻¹) = -1) ∧
      (slTrace (B * C) = 1 ∨ slTrace (B * C) = -1) := by
  exact ⟨trace_sign_of_projectiveCube A h.xNontrivial h.xCube,
    trace_zero_of_projectiveSquare B h.yNontrivial h.ySquare,
    trace_zero_of_projectiveSquare C h.zNontrivial h.zSquare,
    trace_sign_of_projectiveCube (B * A⁻¹) h.yxNontrivial h.yxCube,
    trace_sign_of_projectiveCube (C * A⁻¹) h.zxNontrivial h.zxCube,
    trace_sign_of_projectiveCube (B * C) h.yzNontrivial h.yzCube⟩

/-- The trace identity converting the mixed relators involving `B A⁻¹`
to the `AB` trace coordinate. -/
theorem trace_mul_inv {K : Type u} [Field K]
    (A B : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((B * A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace =
      (A : Matrix (Fin 2) (Fin 2) K).trace *
          (B : Matrix (Fin 2) (Fin 2) K).trace -
        ((A * B : Matrix.SpecialLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.trace_fin_two, Matrix.mul_apply]
  ring

/-- After the first five normalized trace choices, the last projective
order-three relator leaves exactly two signs for `tr(BC)`. -/
theorem normalized_last_trace_dichotomy {K : Type u} [Field K]
    (A B C : Matrix.SpecialLinearGroup (Fin 2) K)
    (hBCscalar : IsScalar
      (((B * C) ^ 3 : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K))
    (hBCnscalar : ¬ IsScalar
      (((B * C : Matrix.SpecialLinearGroup (Fin 2) K)) :
        Matrix (Fin 2) (Fin 2) K)) :
    (((B * C : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace = 1) ∨
      (((B * C : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace = -1) := by
  apply trace_eq_one_or_neg_one_of_cube_isScalar
  · exact (B * C).2
  · exact hBCnscalar
  · simpa only [Matrix.SpecialLinearGroup.coe_pow] using hBCscalar

/-- Fricke's relation after the first five trace normalizations, split by
the remaining sign of `tr(BC)`. -/
theorem normalized_fricke_dichotomy {K : Type u} [Field K]
    (A B C : Matrix.SpecialLinearGroup (Fin 2) K)
    (htA : (A : Matrix (Fin 2) (Fin 2) K).trace = 1)
    (htB : (B : Matrix (Fin 2) (Fin 2) K).trace = 0)
    (htC : (C : Matrix (Fin 2) (Fin 2) K).trace = 0)
    (htAB : ((A * B : Matrix.SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).trace = -1)
    (htAC : ((A * C : Matrix.SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).trace = -1)
    (htBC : (((B * C : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace = 1) ∨
      (((B * C : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K).trace = -1)) :
    let t := (((A * B) * C : Matrix.SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).trace
    (t ^ 2 - t + 1 = 0) ∨ (t ^ 2 + t - 1 = 0) := by
  dsimp only
  rcases htBC with htBC | htBC
  · left
    exact Submission.FrickeTrace.fricke_trace_section7
      (A : Matrix (Fin 2) (Fin 2) K)
      (B : Matrix (Fin 2) (Fin 2) K)
      (C : Matrix (Fin 2) (Fin 2) K)
      A.2 B.2 C.2 htA htB htC htAB htAC htBC
  · right
    have h := Submission.FrickeTrace.fricke_trace
      (A : Matrix (Fin 2) (Fin 2) K)
      (B : Matrix (Fin 2) (Fin 2) K)
      (C : Matrix (Fin 2) (Fin 2) K) A.2 B.2 C.2
    have htAB' : ((A : Matrix (Fin 2) (Fin 2) K) * B).trace = -1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using htAB
    have htAC' : ((A : Matrix (Fin 2) (Fin 2) K) * C).trace = -1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using htAC
    have htBC' : ((B : Matrix (Fin 2) (Fin 2) K) * C).trace = -1 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using htBC
    rw [htA, htB, htC, htAB', htAC', htBC'] at h
    ring_nf at h
    have h' :
        ((A : Matrix (Fin 2) (Fin 2) K) * B * C).trace ^ 2 +
          ((A : Matrix (Fin 2) (Fin 2) K) * B * C).trace - 1 = 0 := by
      linear_combination h
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using h'

/-- Two special-linear lifts represent the same projective element when they
differ by the central sign. -/
def SameProjectiveLift {K : Type u} [CommRing K]
    (A A' : SL2 K) : Prop := A' = A ∨ A' = -A

/-- Change the central sign, if necessary, to make the trace equal to one. -/
noncomputable def normalizeTraceOne {K : Type u} [Field K]
    (A : SL2 K) : SL2 K := by
  classical
  exact if slTrace A = 1 then A else -A

theorem sameProjectiveLift_normalizeTraceOne
    {K : Type u} [Field K] (A : SL2 K) :
    SameProjectiveLift A (normalizeTraceOne A) := by
  classical
  simp only [SameProjectiveLift, normalizeTraceOne]
  split <;> simp_all

theorem trace_normalizeTraceOne {K : Type u} [Field K] [CharZero K]
    (A : SL2 K) (hA : slTrace A = 1 ∨ slTrace A = -1) :
    slTrace (normalizeTraceOne A) = 1 := by
  classical
  rcases hA with hA | hA
  · simp [normalizeTraceOne, hA]
  · have hne : (-1 : K) ≠ 1 := by norm_num
    simp [normalizeTraceOne, hA, hne]

/-- Once the first lift is fixed, change the sign of a second lift so that
the mixed trace `tr(B A⁻¹)` is one. -/
noncomputable def normalizeMixedTrace {K : Type u} [Field K]
    (A B : SL2 K) : SL2 K := by
  classical
  exact if slTrace (B * A⁻¹) = 1 then B else -B

theorem sameProjectiveLift_normalizeMixedTrace
    {K : Type u} [Field K] (A B : SL2 K) :
    SameProjectiveLift B (normalizeMixedTrace A B) := by
  classical
  simp only [SameProjectiveLift, normalizeMixedTrace]
  split <;> simp_all

theorem trace_normalizeMixedTrace {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (hBA : slTrace (B * A⁻¹) = 1 ∨ slTrace (B * A⁻¹) = -1) :
    slTrace (normalizeMixedTrace A B * A⁻¹) = 1 := by
  classical
  rcases hBA with hBA | hBA
  · simp [normalizeMixedTrace, hBA]
  · have hne : (-1 : K) ≠ 1 := by norm_num
    simp [normalizeMixedTrace, hBA, hne]

theorem trace_normalizeMixedTrace_of_trace_zero
    {K : Type u} [Field K]
    (A B : SL2 K) (hB : slTrace B = 0) :
    slTrace (normalizeMixedTrace A B) = 0 := by
  classical
  simp only [normalizeMixedTrace]
  split <;> simp_all

/-- Normalizing the first lift preserves the two possible signs of a mixed
trace. -/
theorem mixed_trace_sign_after_normalizeFirst
    {K : Type u} [Field K] [CharZero K]
    (A B : SL2 K)
    (hA : slTrace A = 1 ∨ slTrace A = -1)
    (hBA : slTrace (B * A⁻¹) = 1 ∨ slTrace (B * A⁻¹) = -1) :
    slTrace (B * (normalizeTraceOne A)⁻¹) = 1 ∨
      slTrace (B * (normalizeTraceOne A)⁻¹) = -1 := by
  classical
  rcases hA with hA | hA <;> rcases hBA with hBA | hBA
  · left
    simp [normalizeTraceOne, hA, hBA]
  · right
    simp [normalizeTraceOne, hA, hBA]
  · right
    have hne : (-1 : K) ≠ 1 := by norm_num
    simp [normalizeTraceOne, hA, hBA, hne]
  · left
    have hne : (-1 : K) ≠ 1 := by norm_num
    simp [normalizeTraceOne, hA, hBA, hne]

theorem trace_mul_sign_of_sameProjectiveLifts
    {K : Type u} [Field K]
    {B B' C C' : SL2 K}
    (hB : SameProjectiveLift B B') (hC : SameProjectiveLift C C')
    (hBC : slTrace (B * C) = 1 ∨ slTrace (B * C) = -1) :
    slTrace (B' * C') = 1 ∨ slTrace (B' * C') = -1 := by
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    rcases hBC with hBC | hBC
  all_goals simp_all

/-- The sign choices on three lifts can normalize the first five Fricke
coordinates.  The sixth coordinate retains a two-sign dichotomy. -/
theorem exists_normalized_section7_lifts
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K)
    (hA : slTrace A = 1 ∨ slTrace A = -1)
    (hB : slTrace B = 0) (hC : slTrace C = 0)
    (hBA : slTrace (B * A⁻¹) = 1 ∨ slTrace (B * A⁻¹) = -1)
    (hCA : slTrace (C * A⁻¹) = 1 ∨ slTrace (C * A⁻¹) = -1)
    (hBC : slTrace (B * C) = 1 ∨ slTrace (B * C) = -1) :
    ∃ A' B' C' : SL2 K,
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      (slTrace (B' * C') = 1 ∨ slTrace (B' * C') = -1) := by
  let A' := normalizeTraceOne A
  let B' := normalizeMixedTrace A' B
  let C' := normalizeMixedTrace A' C
  have hA' : slTrace A' = 1 := trace_normalizeTraceOne A hA
  have hBA'raw : slTrace (B * A'⁻¹) = 1 ∨
      slTrace (B * A'⁻¹) = -1 :=
    mixed_trace_sign_after_normalizeFirst A B hA hBA
  have hCA'raw : slTrace (C * A'⁻¹) = 1 ∨
      slTrace (C * A'⁻¹) = -1 :=
    mixed_trace_sign_after_normalizeFirst A C hA hCA
  have hB' : slTrace B' = 0 :=
    trace_normalizeMixedTrace_of_trace_zero A' B hB
  have hC' : slTrace C' = 0 :=
    trace_normalizeMixedTrace_of_trace_zero A' C hC
  have hBA' : slTrace (B' * A'⁻¹) = 1 :=
    trace_normalizeMixedTrace A' B hBA'raw
  have hCA' : slTrace (C' * A'⁻¹) = 1 :=
    trace_normalizeMixedTrace A' C hCA'raw
  have htAB := trace_mul_inv A' B'
  have htAC := trace_mul_inv A' C'
  have hAB' : slTrace (A' * B') = -1 := by
    change slTrace (B' * A'⁻¹) =
      slTrace A' * slTrace B' - slTrace (A' * B') at htAB
    rw [hBA', hA', hB'] at htAB
    linear_combination htAB
  have hAC' : slTrace (A' * C') = -1 := by
    change slTrace (C' * A'⁻¹) =
      slTrace A' * slTrace C' - slTrace (A' * C') at htAC
    rw [hCA', hA', hC'] at htAC
    linear_combination htAC
  have hsameA : SameProjectiveLift A A' :=
    sameProjectiveLift_normalizeTraceOne A
  have hsameB : SameProjectiveLift B B' :=
    sameProjectiveLift_normalizeMixedTrace A' B
  have hsameC : SameProjectiveLift C C' :=
    sameProjectiveLift_normalizeMixedTrace A' C
  have hBC' : slTrace (B' * C') = 1 ∨ slTrace (B' * C') = -1 :=
    trace_mul_sign_of_sameProjectiveLifts hsameB hsameC hBC
  exact ⟨A', B', C', hsameA, hsameB, hsameC, hA', hB', hC',
    hAB', hAC', hBC'⟩

/-- A nontrivial projective Section 7 triple therefore has normalized lifts
with the stated five trace coordinates and a two-sign final coordinate. -/
theorem exists_normalized_lifts_of_projectiveRelators
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (h : ProjectiveRelatorCertificate A B C) :
    ∃ A' B' C' : SL2 K,
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      (slTrace (B' * C') = 1 ∨ slTrace (B' * C') = -1) := by
  rcases projectiveRelators_trace_constraints A B C h with
    ⟨hA, hB, hC, hBA, hCA, hBC⟩
  exact exists_normalized_section7_lifts A B C hA hB hC hBA hCA hBC

/-- Combining normalization with Fricke gives the two explicit character
branches: the Eisenstein quadratic and the exceptional golden-ratio
quadratic. -/
theorem exists_normalized_lifts_with_fricke_dichotomy
    {K : Type u} [Field K] [CharZero K]
    (A B C : SL2 K) (h : ProjectiveRelatorCertificate A B C) :
    ∃ A' B' C' : SL2 K,
      SameProjectiveLift A A' ∧ SameProjectiveLift B B' ∧
      SameProjectiveLift C C' ∧
      slTrace A' = 1 ∧ slTrace B' = 0 ∧ slTrace C' = 0 ∧
      slTrace (A' * B') = -1 ∧ slTrace (A' * C') = -1 ∧
      let t := slTrace (A' * B' * C')
      (t ^ 2 - t + 1 = 0) ∨ (t ^ 2 + t - 1 = 0) := by
  obtain ⟨A', B', C', hsameA, hsameB, hsameC, htA, htB, htC,
    htAB, htAC, htBC⟩ := exists_normalized_lifts_of_projectiveRelators A B C h
  refine ⟨A', B', C', hsameA, hsameB, hsameC, htA, htB, htC,
    htAB, htAC, ?_⟩
  exact normalized_fricke_dichotomy A' B' C' htA htB htC htAB htAC htBC

end

end Submission.Section7TraceNormalization
