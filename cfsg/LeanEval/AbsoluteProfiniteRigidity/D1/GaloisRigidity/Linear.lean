module

public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity.Generation
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# D1 node GR: linear algebra of `SL(2, k)`-triples

Blueprint node D1.a (Theorem 6.1), linear algebra. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `nf_exists`, `classify_one`, `classify_neg`, `triple_nf`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

section Lin

variable {k : Type} [Field k]

/-- `M` is a scalar matrix. -/
def IsSc (M : SL2 k) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
    (M : Matrix (Fin 2) (Fin 2) k) 0 0 = (M : Matrix (Fin 2) (Fin 2) k) 1 1

/-- Trace. -/
def tr2 (M : SL2 k) : k := (M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1

/-- Determinant-one condition of an `SL₂` matrix in coordinates. -/
theorem det2 (M : SL2 k) : (M : Matrix (Fin 2) (Fin 2) k) 0 0 * (M : Matrix (Fin 2) (Fin 2) k) 1 1 -
    (M : Matrix (Fin 2) (Fin 2) k) 0 1 * (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
  have h := M.2
  rwa [det_fin_two] at h

/-- `M` projects to the identity of `PSL₂` iff it is scalar. -/
theorem proj_eq_one_iff (M : SL2 k) : PSL2.proj M = 1 ↔ IsSc M := by
  unfold PSL2.proj
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, SpecialLinearGroup.mem_center_iff]
  have h := det2 M
  constructor
  · rintro ⟨r, hr, hM⟩
    have e : ∀ i j, (M : Matrix (Fin 2) (Fin 2) k) i j = (scalar (Fin 2) r) i j := by
      intro i j; rw [← hM]
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp at e00 e01 e10 e11
    exact ⟨e01, e10, by rw [e00, e11]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(M : Matrix (Fin 2) (Fin 2) k) 0 0, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      rw [← h3] at h
      rw [h1, h2] at h
      linear_combination h
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/-- Scalar matrices project to the identity of `PSL₂`. -/
theorem isSc_proj (M : SL2 k) (h : IsSc M) : PSL2.proj M = 1 := (proj_eq_one_iff M).2 h

/-- If `proj M ^ 3 = 1` then `M` is scalar or `tr M ^ 2 = 1`. -/
theorem cube_dich (M : SL2 k) (h : PSL2.proj M ^ 3 = 1) : IsSc M ∨ tr2 M ^ 2 = 1 := by
  have h3 : PSL2.proj (M * M * M) = 1 := by
    rw [← h]; simp [pow_succ]
  have hd := det2 M
  rw [proj_eq_one_iff] at h3
  obtain ⟨c1, c2, c3⟩ := h3
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at c1 c2 c3
  by_cases hs : IsSc M
  · exact Or.inl hs
  · right
    unfold IsSc at hs
    unfold tr2
    by_contra hne
    apply hs
    have key : ((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 - 1 ≠ 0 := by
      intro h0; apply hne; linear_combination h0
    have e1 : (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
      have : (((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 - 1) *
          (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by grind
      exact (mul_eq_zero.mp this).resolve_left key
    have e2 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
      have : (((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 - 1) *
          (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by grind
      exact (mul_eq_zero.mp this).resolve_left key
    have e3 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 = (M : Matrix (Fin 2) (Fin 2) k) 1 1 := by
      have : (((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 - 1) *
          ((M : Matrix (Fin 2) (Fin 2) k) 0 0 - (M : Matrix (Fin 2) (Fin 2) k) 1 1) = 0 := by grind
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left key)
    exact ⟨e1, e2, e3⟩

/-- If `proj M ^ 2 = 1` then `M` is scalar or `tr M = 0`. -/
theorem sq_dich (M : SL2 k) (h : PSL2.proj M ^ 2 = 1) : IsSc M ∨ tr2 M = 0 := by
  have h3 : PSL2.proj (M * M) = 1 := by
    rw [← h]; simp [pow_two]
  have hd := det2 M
  rw [proj_eq_one_iff] at h3
  obtain ⟨c1, c2, c3⟩ := h3
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] at c1 c2 c3
  by_cases hs : IsSc M
  · exact Or.inl hs
  · right
    unfold IsSc at hs
    unfold tr2
    by_contra hne
    apply hs
    have e1 : (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
      have : ((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) *
          (M : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by grind
      exact (mul_eq_zero.mp this).resolve_left hne
    have e2 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
      have : ((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) *
          (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by grind
      exact (mul_eq_zero.mp this).resolve_left hne
    have e3 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 = (M : Matrix (Fin 2) (Fin 2) k) 1 1 := by
      have : ((M : Matrix (Fin 2) (Fin 2) k) 0 0 + (M : Matrix (Fin 2) (Fin 2) k) 1 1) *
          ((M : Matrix (Fin 2) (Fin 2) k) 0 0 - (M : Matrix (Fin 2) (Fin 2) k) 1 1) = 0 := by grind
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    exact ⟨e1, e2, e3⟩

/-- The normal form of `x`. -/
def nfX (μ : k) (h : μ ^ 2 - μ + 1 = 0) : SL2 k :=
  ⟨!![0, μ - 1; μ, 1], by simp [det_fin_two]; linear_combination (-1 : k) * h⟩

/-- The normal form of `z`. -/
def nfZ (p q r : k) (h : -p ^ 2 - q * r = 1) : SL2 k :=
  ⟨!![p, q; r, -p], by simp [det_fin_two]; linear_combination h⟩

/-- The trace is conjugation invariant. -/
theorem tr2_conj (g M : SL2 k) : tr2 (g * M * g⁻¹) = tr2 M := by
  unfold tr2
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  have hg := det2 g
  simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Fin.isValue]
  grind

/-- Core algebraic computation for the normal form of the triple: from `A v = μ B v` deduce the
  action on the second basis vector. -/
theorem core_alg (a00 a01 a10 a11 v0 v1 w0 w1 μ : k)
    (h1 : v0 * w1 - w0 * v1 = 1) (h2 : a00 * v0 + a01 * v1 = μ * w0)
    (h3 : a10 * v0 + a11 * v1 = μ * w1) (h4 : a00 + a11 = 1) (h5 : a00 * a11 - a01 * a10 = 1)
    (h6 : μ ^ 2 - μ + 1 = 0) :
    a00 * w0 + a01 * w1 = (μ - 1) * v0 + w0 ∧ a10 * w0 + a11 * w1 = (μ - 1) * v1 + w1 := by
  have e00 : w1 * (a00 * v0 + a01 * v1) - w0 * (a10 * v0 + a11 * v1) = 0 := by
    linear_combination w1 * h2 - w0 * h3
  have e10 : -v1 * (a00 * v0 + a01 * v1) + v0 * (a10 * v0 + a11 * v1) = μ := by
    linear_combination (-v1) * h2 + v0 * h3 + μ * h1
  have e11 : -v1 * (a00 * w0 + a01 * w1) + v0 * (a10 * w0 + a11 * w1) = 1 := by
    grind
  have e01 : w1 * (a00 * w0 + a01 * w1) - w0 * (a10 * w0 + a11 * w1) = μ - 1 := by
    grind
  constructor <;> grind

/-- From `A P = P X` deduce `P⁻¹ A P = X`. -/
theorem conj_eq_of (P A X : SL2 k) (h : A * P = P * X) : P⁻¹ * A * P = X := by
  rw [mul_assoc, h]; group

/-- Core of the normal form: a basis `v, Bv` with `A v = μ B v`. -/
theorem nf_core (A B : SL2 k) (μ : k) (hμ : μ ^ 2 - μ + 1 = 0)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (v0 v1 : k)
    (hdet : v0 * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v1) -
      ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v1) * v1 = 1)
    (hAv0 : (A : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (A : Matrix (Fin 2) (Fin 2) k) 0 1 * v1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v1))
    (hAv1 : (A : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (A : Matrix (Fin 2) (Fin 2) k) 1 1 * v1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v1)) :
    ∃ P : SL2 k, P⁻¹ * A * P = nfX μ hμ ∧ P⁻¹ * B * P = gy := by
  obtain ⟨P, hP⟩ : ∃ P : SL2 k, (P : Matrix (Fin 2) (Fin 2) k) =
      !![v0, (B : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v1;
      v1, (B : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v1] :=
    ⟨⟨_, by simp [det_fin_two]; linear_combination hdet⟩, rfl⟩
  refine ⟨P, ?_, ?_⟩
  · apply conj_eq_of
    apply Subtype.ext
    have hAd := det2 A
    have hAt : (A : Matrix (Fin 2) (Fin 2) k) 0 0 + (A : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := hA
    obtain ⟨c0, c1⟩ := core_alg _ _ _ _ v0 v1 _ _ μ hdet hAv0 hAv1 hAt hAd hμ
    have hX : ((nfX μ hμ : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![0, μ - 1; μ, 1] := rfl
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hX, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · linear_combination hAv0
    · linear_combination c0
    · linear_combination hAv1
    · linear_combination c1
  · apply conj_eq_of
    apply Subtype.ext
    have hBd := det2 B
    have hBt : (B : Matrix (Fin 2) (Fin 2) k) 0 0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := hB
    have hY : ((gy : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![0, -1; 1, 0] := rfl
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hY, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> grind

/-- Algebraic independence statement: `v` and `B v` are linearly independent when `A v = μ B v`, `tr
  A = 1`, `tr B = 0`. -/
theorem indep_alg [CharZero k] (a00 a01 a10 a11 b00 b01 b10 b11 μ v0 v1 : k)
    (hA : a00 * a11 - a01 * a10 = 1) (hAt : a00 + a11 = 1)
    (hB : b00 * b11 - b01 * b10 = 1) (hBt : b00 + b11 = 0) (hμ : μ ^ 2 - μ + 1 = 0)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0)
    (e0 : a00 * v0 + a01 * v1 = μ * (b00 * v0 + b01 * v1))
    (e1 : a10 * v0 + a11 * v1 = μ * (b10 * v0 + b11 * v1)) :
    v0 * (b10 * v0 + b11 * v1) - (b00 * v0 + b01 * v1) * v1 ≠ 0 := by
  intro hd
  obtain ⟨c, hc0, hc1⟩ : ∃ c, b00 * v0 + b01 * v1 = c * v0 ∧ b10 * v0 + b11 * v1 = c * v1 := by
    rcases hv with h | h
    · refine ⟨(b00 * v0 + b01 * v1) / v0, ?_, ?_⟩
      · field_simp
      · field_simp; linear_combination hd
    · refine ⟨(b10 * v0 + b11 * v1) / v1, ?_, ?_⟩
      · field_simp; linear_combination -hd
      · field_simp
  have hc2 : (c ^ 2 + 1) * v0 = 0 ∧ (c ^ 2 + 1) * v1 = 0 := by
    constructor
    · linear_combination (b00 * v0 + b01 * v1) * hBt - v0 * hB - (b00 + c) * hc0 - b01 * hc1
    · linear_combination (b10 * v0 + b11 * v1) * hBt - v1 * hB - b10 * hc0 - (b11 + c) * hc1
  have hc : c ^ 2 + 1 = 0 := by
    rcases hv with h | h
    · exact (mul_eq_zero.mp hc2.1).resolve_right h
    · exact (mul_eq_zero.mp hc2.2).resolve_right h
  have hE0 : a00 * v0 + a01 * v1 = μ * c * v0 := by linear_combination e0 + μ * hc0
  have hE1 : a10 * v0 + a11 * v1 = μ * c * v1 := by linear_combination e1 + μ * hc1
  have hm2 : ((μ * c) ^ 2 - μ * c + 1) * v0 = 0 ∧ ((μ * c) ^ 2 - μ * c + 1) * v1 = 0 := by
    constructor
    · linear_combination (1 - a00 - μ * c) * hE0 - a01 * hE1 + (a00 * v0 + a01 * v1) * hAt - v0 * hA
    · linear_combination -a10 * hE0 + (1 - a11 - μ * c) * hE1 + (a10 * v0 + a11 * v1) * hAt - v1 * hA
  have hm : (μ * c) ^ 2 - μ * c + 1 = 0 := by
    rcases hv with h | h
    · exact (mul_eq_zero.mp hm2.1).resolve_right h
    · exact (mul_eq_zero.mp hm2.2).resolve_right h
  have h1 : μ * c = 2 - μ := by linear_combination (-1) * hm + μ ^ 2 * hc - hμ
  have h2 : 2 * μ ^ 2 - 4 * μ + 4 = 0 := by linear_combination μ ^ 2 * hc - (μ * c + 2 - μ) * h1
  have h3' : 2 * (μ - 1) = 0 := by linear_combination -(h2 - 2 * hμ)
  have h3 : μ = 1 := by
    have := (mul_eq_zero.mp h3').resolve_left two_ne_zero
    linear_combination this
  rw [h3] at hμ
  norm_num at hμ

/-- Existence of a vector `v` with `det (v, Bv) = 1` and `A v = μ B v`. -/
theorem nf_vec [IsAlgClosed k] [CharZero k] (A B : SL2 k) (μ : k) (hμ : μ ^ 2 - μ + 1 = 0)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (hBA : tr2 (B * A⁻¹) = 1) :
    ∃ v0 v1 : k,
    v0 * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v1) -
      ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v1) * v1 = 1 ∧
    (A : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (A : Matrix (Fin 2) (Fin 2) k) 0 1 * v1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v1) ∧
    (A : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (A : Matrix (Fin 2) (Fin 2) k) 1 1 * v1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v1) := by
  have hAd := det2 A
  have hBd := det2 B
  have hAt : (A : Matrix (Fin 2) (Fin 2) k) 0 0 + (A : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := hA
  have hBt : (B : Matrix (Fin 2) (Fin 2) k) 0 0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := hB
  have hT : (B : Matrix (Fin 2) (Fin 2) k) 0 0 * (A : Matrix (Fin 2) (Fin 2) k) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) k) 0 1 * (A : Matrix (Fin 2) (Fin 2) k) 1 0 -
      (B : Matrix (Fin 2) (Fin 2) k) 1 0 * (A : Matrix (Fin 2) (Fin 2) k) 0 1 +
      (B : Matrix (Fin 2) (Fin 2) k) 1 1 * (A : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := by
    have := hBA
    unfold tr2 at this
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Fin.isValue] at this
    linear_combination this
  set Q : Matrix (Fin 2) (Fin 2) k := (A : Matrix (Fin 2) (Fin 2) k) - μ • (B : Matrix (Fin 2) (Fin 2) k)
    with hQ
  have hQd : Q.det = 0 := by
    rw [hQ, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hAd + μ ^ 2 * hBd - μ * hT + hμ
  obtain ⟨v, hv, hQv⟩ := (exists_mulVec_eq_zero_iff).mpr hQd
  have e0 : (A : Matrix (Fin 2) (Fin 2) k) 0 0 * v 0 + (A : Matrix (Fin 2) (Fin 2) k) 0 1 * v 1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v 0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v 1) := by
    have := congrFun hQv 0
    simp [hQ, mulVec, dotProduct, Fin.sum_univ_two, sub_mul, mul_assoc] at this
    linear_combination this
  have e1 : (A : Matrix (Fin 2) (Fin 2) k) 1 0 * v 0 + (A : Matrix (Fin 2) (Fin 2) k) 1 1 * v 1 =
      μ * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v 0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v 1) := by
    have := congrFun hQv 1
    simp [hQ, mulVec, dotProduct, Fin.sum_univ_two, sub_mul, mul_assoc] at this
    linear_combination this
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    ext i; fin_cases i <;> simp [hcon.1, hcon.2]
  have hd := indep_alg _ _ _ _ _ _ _ _ μ (v 0) (v 1) hAd hAt hBd hBt hμ hv' e0 e1
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v 0 * ((B : Matrix (Fin 2) (Fin 2) k) 1 0 * v 0 + (B : Matrix (Fin 2) (Fin 2) k) 1 1 * v 1) -
      ((B : Matrix (Fin 2) (Fin 2) k) 0 0 * v 0 + (B : Matrix (Fin 2) (Fin 2) k) 0 1 * v 1) * v 1) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hd
    rw [← hs]; norm_num
  have ht : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
  refine ⟨s⁻¹ * v 0, s⁻¹ * v 1, ?_, ?_, ?_⟩
  · linear_combination (-(s⁻¹) ^ 2) * hs + (s⁻¹ * s + 1) * ht
  · linear_combination s⁻¹ * e0
  · linear_combination s⁻¹ * e1

/-- Normal form: conjugate `A, B, C` to `nfX`, `gy` and `nfZ p q r` with `p = 1 + qμ + r(μ-1)`. -/
theorem nf_exists [IsAlgClosed k] [CharZero k] (A B C : SL2 k) (μ : k) (hμ : μ ^ 2 - μ + 1 = 0)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (hC : tr2 C = 0)
    (hBA : tr2 (B * A⁻¹) = 1) (hCA : tr2 (C * A⁻¹) = 1) :
    ∃ g : SL2 k, g * A * g⁻¹ = nfX μ hμ ∧ g * B * g⁻¹ = gy ∧
      ∃ (p q r : k) (hd : -p ^ 2 - q * r = 1), g * C * g⁻¹ = nfZ p q r hd ∧
        p = 1 + q * μ + r * (μ - 1) := by
  obtain ⟨v0, v1, h1, h2, h3⟩ := nf_vec A B μ hμ hA hB hBA
  obtain ⟨P, hPA, hPB⟩ := nf_core A B μ hμ hA hB v0 v1 h1 h2 h3
  refine ⟨P⁻¹, by simpa using hPA, by simpa using hPB, ?_⟩
  set C' : SL2 k := P⁻¹ * C * P⁻¹⁻¹ with hC'
  have htr : tr2 C' = 0 := by rw [hC', tr2_conj]; exact hC
  have hdet := det2 C'
  have htr' : (C' : Matrix (Fin 2) (Fin 2) k) 0 0 + (C' : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := htr
  have hrel : tr2 (C' * (nfX μ hμ)⁻¹) = 1 := by
    have : C' * (nfX μ hμ)⁻¹ = P⁻¹ * (C * A⁻¹) * P⁻¹⁻¹ := by
      rw [← hPA, hC']; group
    rw [this, tr2_conj]; exact hCA
  have hX : ((nfX μ hμ : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![0, μ - 1; μ, 1] := rfl
  have hrel' := hrel
  unfold tr2 at hrel'
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, hX,
    mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Fin.isValue] at hrel'
  refine ⟨(C' : Matrix (Fin 2) (Fin 2) k) 0 0, (C' : Matrix (Fin 2) (Fin 2) k) 0 1,
    (C' : Matrix (Fin 2) (Fin 2) k) 1 0, ?_, ?_, ?_⟩
  · linear_combination hdet - (C' : Matrix (Fin 2) (Fin 2) k) 0 0 * htr'
  · apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [nfZ]
    linear_combination htr'
  · simp at hrel'
    linear_combination hrel'

/-- Matrix of `nfX μ`. -/
theorem coe_nfX (μ : k) (hμ : μ ^ 2 - μ + 1 = 0) :
    ((nfX μ hμ : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![0, μ - 1; μ, 1] := rfl
/-- Matrix of `nfZ p q r`. -/
theorem coe_nfZ (p q r : k) (hd : -p ^ 2 - q * r = 1) :
    ((nfZ p q r hd : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![p, q; r, -p] := rfl
/-- Matrix of `gy`. -/
theorem coe_gy : ((gy : SL2 k) : Matrix (Fin 2) (Fin 2) k) = !![0, -1; 1, 0] := rfl

/-- Trace of `gy * nfZ p q r` is `q - r`. -/
theorem nf_tr_BC (p q r : k) (hd : -p ^ 2 - q * r = 1) : tr2 (gy * nfZ p q r hd) = q - r := by
  simp only [tr2, SpecialLinearGroup.coe_mul, coe_nfZ, coe_gy, coe_nfX]
  simp [mul_apply, Fin.sum_univ_two]
  ring

/-- Trace of `nfX * gy * nfZ` in normal form coordinates. -/
theorem nf_tr_ABC (μ p q r : k) (hμ : μ ^ 2 - μ + 1 = 0) (hd : -p ^ 2 - q * r = 1) :
    tr2 (nfX μ hμ * gy * nfZ p q r hd) = 2 * μ * p - p + q := by
  simp only [tr2, SpecialLinearGroup.coe_mul, coe_nfZ, coe_gy, coe_nfX]
  simp [mul_apply, Fin.sum_univ_two]
  ring

/-- Trace of `nfX * gy * nfX * nfZ` in normal form coordinates. -/
theorem nf_tr_ABAC (μ p q r : k) (hμ : μ ^ 2 - μ + 1 = 0) (hd : -p ^ 2 - q * r = 1) :
    tr2 (nfX μ hμ * gy * nfX μ hμ * nfZ p q r hd) = -μ ^ 2 * q + μ ^ 2 * r - 2 * μ * r + p + r := by
  simp only [tr2, SpecialLinearGroup.coe_mul, coe_nfZ, coe_gy, coe_nfX]
  simp [mul_apply, Fin.sum_univ_two]
  ring

/-- Algebraic consequence of the normal form constraints and `q - r = 1`. -/
theorem alg_one (μ p q r : k) (hμ : μ ^ 2 - μ + 1 = 0) (hd : -p ^ 2 - q * r = 1)
    (hp : p = 1 + q * μ + r * (μ - 1)) (hqr : q - r = 1) :
    (2 * μ * p - p + q) ^ 2 - (2 * μ * p - p + q) + 1 = 0 := by
  grind


/-- An algebraically closed field of characteristic zero contains a root of `μ² - μ + 1`. -/
theorem exists_root_mu (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ μ : k, μ ^ 2 - μ + 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : k) (by norm_num : 0 < 2)
  refine ⟨(1 + s) / 2, ?_⟩
  field_simp
  linear_combination hs

/-- Conjugation of a triple product is the product of conjugates. -/
theorem conj_abc (A B C g : SL2 k) : g * (A * B * C) * g⁻¹ = (g * A * g⁻¹) * (g * B * g⁻¹) * (g * C * g⁻¹) := by
  group

/-- If `tr (BC) = 1`, then `tr (ABC)` is a root of `X² - X + 1`. -/
theorem classify_one [IsAlgClosed k] [CharZero k] (A B C : SL2 k)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (hC : tr2 C = 0)
    (hBA : tr2 (B * A⁻¹) = 1) (hCA : tr2 (C * A⁻¹) = 1) (hBC : tr2 (B * C) = 1) :
    tr2 (A * B * C) ^ 2 - tr2 (A * B * C) + 1 = 0 := by
  obtain ⟨μ, hμ⟩ := exists_root_mu k
  obtain ⟨g, hgA, hgB, p, q, r, hd, hgC, hp⟩ := nf_exists A B C μ hμ hA hB hC hBA hCA
  have e1 : tr2 (A * B * C) = 2 * μ * p - p + q := by
    rw [← tr2_conj g, conj_abc, hgA, hgB, hgC, nf_tr_ABC]
  have e2 : tr2 (B * C) = q - r := by
    rw [← tr2_conj g, show g * (B * C) * g⁻¹ = (g * B * g⁻¹) * (g * C * g⁻¹) by group, hgB, hgC,
      nf_tr_BC]
  rw [e1]
  exact alg_one μ p q r hμ hd hp (e2.symm.trans hBC)

/-- If `tr (BC) = -1`, then `tr (ABAC) = 0`. -/
theorem classify_neg [IsAlgClosed k] [CharZero k] (A B C : SL2 k)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (hC : tr2 C = 0)
    (hBA : tr2 (B * A⁻¹) = 1) (hCA : tr2 (C * A⁻¹) = 1) (hBC : tr2 (B * C) = -1) :
    tr2 (A * B * A * C) = 0 := by
  obtain ⟨μ, hμ⟩ := exists_root_mu k
  obtain ⟨g, hgA, hgB, p, q, r, hd, hgC, hp⟩ := nf_exists A B C μ hμ hA hB hC hBA hCA
  have e1 : tr2 (A * B * A * C) = -μ ^ 2 * q + μ ^ 2 * r - 2 * μ * r + p + r := by
    rw [← tr2_conj g, show g * (A * B * A * C) * g⁻¹ =
      (g * A * g⁻¹) * (g * B * g⁻¹) * (g * A * g⁻¹) * (g * C * g⁻¹) by group, hgA, hgB, hgC,
      nf_tr_ABAC]
  have e2 : tr2 (B * C) = q - r := by
    rw [← tr2_conj g, show g * (B * C) * g⁻¹ = (g * B * g⁻¹) * (g * C * g⁻¹) by group, hgB, hgC,
      nf_tr_BC]
  have hqr : r = q + 1 := by linear_combination (hBC.symm.trans e2)
  rw [e1, hp, hqr]
  linear_combination hμ


/-- Normal form when `tr (BC) = 1`: the triple is conjugate to `(nfX T, gy, nfZ 0 T (T-1))` with `T²
  - T + 1 = 0`. -/
theorem triple_nf [IsAlgClosed k] [CharZero k] (A B C : SL2 k)
    (hA : tr2 A = 1) (hB : tr2 B = 0) (hC : tr2 C = 0)
    (hBA : tr2 (B * A⁻¹) = 1) (hCA : tr2 (C * A⁻¹) = 1) (hBC : tr2 (B * C) = 1) :
    ∃ (T : k) (hT : T ^ 2 - T + 1 = 0) (hd : -(0 : k) ^ 2 - T * (T - 1) = 1) (g : SL2 k),
      g * A * g⁻¹ = nfX T hT ∧ g * B * g⁻¹ = gy ∧ g * C * g⁻¹ = nfZ 0 T (T - 1) hd := by
  have hT := classify_one A B C hA hB hC hBA hCA hBC
  set T := tr2 (A * B * C) with hTdef
  obtain ⟨g, hgA, hgB, p, q, r, hd, hgC, hp⟩ := nf_exists A B C T hT hA hB hC hBA hCA
  have e1 : T = 2 * T * p - p + q := by
    have := nf_tr_ABC T p q r hT hd
    rw [← hgA, ← hgB, ← hgC, ← conj_abc, tr2_conj] at this
    exact this
  have e2 : tr2 (B * C) = q - r := by
    rw [← tr2_conj g, show g * (B * C) * g⁻¹ = (g * B * g⁻¹) * (g * C * g⁻¹) by group, hgB, hgC,
      nf_tr_BC]
  have hqr : q - r = 1 := e2.symm.trans hBC
  have hp0 : p = 0 := by
    have h2 : 2 * p = 0 := by grind
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hq : q = T := by rw [hp0] at e1; linear_combination -e1
  have hr : r = T - 1 := by linear_combination hq - hqr
  have hd' : -(0 : k) ^ 2 - T * (T - 1) = 1 := by
    rw [hp0, hq, hr] at hd; exact hd
  refine ⟨T, hT, hd', g, hgA, hgB, ?_⟩
  rw [hgC]
  apply Subtype.ext
  simp [coe_nfZ, hp0, hq, hr]

end Lin
end AbsoluteProfiniteRigidity.Submission.D1
