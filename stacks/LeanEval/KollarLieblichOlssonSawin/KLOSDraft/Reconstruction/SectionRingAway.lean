module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingDef

set_option maxSynthPendingDepth 3

/-!
# Degree-zero localizations of the section ring, as subrings of `K`

For `c ∈ V n` (`n ≥ 1`, `c ≠ 0`) and `g = c T^n ∈ SecRing V`, the degree-zero localization
`A⁰_g` embeds into `K` by `a T^{kn} / g^k ↦ a / c^k`; its image is
`{y | ∃ k, y c^k ∈ V (k n)}` (KLOS EF-15).
-/

@[expose] public noncomputable section

open Polynomial HomogeneousLocalization

namespace KLOS

universe u

variable {K : Type u} [Field K] {V : ℕ → AddSubgroup K} [GradedFamily V]

/-- Evaluation `T ↦ 1`. -/
def secEval : SecRing V →+* K := (Polynomial.evalRingHom 1).comp (SecRing V).subtype

theorem secEval_secMonomial (m : ℕ) (a : K) (ha : a ∈ V m) : secEval (secMonomial m a ha) = a := by
  simp [secEval, secMonomial]

theorem secEval_eq_coeff {m : ℕ} {p : SecRing V} (hp : p ∈ secGrade V m) :
    secEval p = p.1.coeff m := by
  rw [secEval]
  simp only [RingHom.comp_apply, evalRingHom, SubringClass.coe_subtype]
  have h := eq_monomial_of_mem_secGrade hp
  show eval 1 p.1 = _
  conv_lhs => rw [h]
  simp

theorem secEval_injOn {m : ℕ} {p q : SecRing V} (hp : p ∈ secGrade V m) (hq : q ∈ secGrade V m)
    (h : secEval p = secEval q) : p = q := by
  rw [secEval_eq_coeff hp, secEval_eq_coeff hq] at h
  apply Subtype.ext
  rw [eq_monomial_of_mem_secGrade hp, eq_monomial_of_mem_secGrade hq, h]

variable {n : ℕ} {c : K} (hc : c ∈ V n) (hc0 : c ≠ 0)

/-- The monomial `c T^n`. -/
abbrev secG : SecRing V := secMonomial n c hc

include hc0 in
theorem isUnit_secEval_secG : IsUnit (secEval (secG hc)) := by
  rw [secG, secEval_secMonomial]; exact IsUnit.mk0 _ hc0

/-- The embedding of the degree-0 localization at `c T^n` into `K`. -/
def awayEval (hc : c ∈ V n) (hc0 : c ≠ 0) :
    HomogeneousLocalization.Away (secGrade V) (secG hc) →+* K :=
  (IsLocalization.Away.lift (secG hc) (isUnit_secEval_secG hc hc0)).comp
    (algebraMap (HomogeneousLocalization.Away (secGrade V) (secG hc))
      (Localization.Away (secG hc)))

theorem awayEval_mk (hc : c ∈ V n) (hc0 : c ≠ 0) {d : ℕ} (hf : secG hc ∈ secGrade V d)
    (k : ℕ) (a : SecRing V) (ha : a ∈ secGrade V (k • d)) :
    awayEval hc hc0 (HomogeneousLocalization.Away.mk (secGrade V) hf k a ha) =
      secEval a / c ^ k := by
  have h1 : algebraMap (HomogeneousLocalization.Away (secGrade V) (secG hc))
      (Localization.Away (secG hc)) (HomogeneousLocalization.Away.mk (secGrade V)
      hf k a ha) = Localization.mk a ⟨secG hc ^ k, by use k⟩ :=
    HomogeneousLocalization.Away.val_mk (𝒜 := secGrade V) k hf a ha
  unfold awayEval
  rw [RingHom.comp_apply, h1, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  show secEval a = secEval (secG hc ^ k) * (secEval a / c ^ k)
  rw [map_pow, secEval_secMonomial]
  field_simp

theorem secEval_mem {m : ℕ} {a : SecRing V} (ha : a ∈ secGrade V m) : secEval a ∈ V m := by
  rw [secEval_eq_coeff ha]; exact a.2 m

theorem awayEval_injective (hc : c ∈ V n) (hc0 : c ≠ 0) :
    Function.Injective (awayEval hc hc0) := by
  intro x y hxy
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (secGrade V) (secMonomial_mem n c hc) x
  obtain ⟨k', a', ha', rfl⟩ := HomogeneousLocalization.Away.mk_surjective (secGrade V) (secMonomial_mem n c hc) y
  rw [awayEval_mk hc hc0 (secMonomial_mem n c hc), awayEval_mk hc hc0 (secMonomial_mem n c hc)] at hxy
  have hcc : c ^ k ≠ 0 := pow_ne_zero _ hc0
  have hcc' : c ^ k' ≠ 0 := pow_ne_zero _ hc0
  have h1 : secEval a * c ^ k' = secEval a' * c ^ k := by
    field_simp at hxy; linear_combination hxy
  have hm1 : a * secG hc ^ k' ∈ secGrade V (k • n + k' • n) :=
    SetLike.mul_mem_graded ha (SetLike.pow_mem_graded k' (secMonomial_mem n c hc))
  have hm2 : a' * secG hc ^ k ∈ secGrade V (k • n + k' • n) := by
    have := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded k (secMonomial_mem n c hc))
    rwa [show k' • n + k • n = k • n + k' • n from add_comm _ _] at this
  have h2 : a * secG hc ^ k' = a' * secG hc ^ k := by
    apply secEval_injOn hm1 hm2
    rw [map_mul, map_mul, map_pow, map_pow, secEval_secMonomial]
    exact h1
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
  exact congrArg _ (by rw [mul_comm, h2, mul_comm])

theorem mem_range_awayEval (hc : c ∈ V n) (hc0 : c ≠ 0) (y : K) :
    y ∈ (awayEval hc hc0).range ↔ ∃ k : ℕ, y * c ^ k ∈ V (k • n) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (secGrade V) (secMonomial_mem n c hc) x
    refine ⟨k, ?_⟩
    rw [awayEval_mk hc hc0 (secMonomial_mem n c hc), div_mul_cancel₀ _ (pow_ne_zero _ hc0)]
    exact secEval_mem ha
  · rintro ⟨k, hk⟩
    refine ⟨HomogeneousLocalization.Away.mk (secGrade V) (secMonomial_mem n c hc) k
      (secMonomial (k • n) (y * c ^ k) hk) (secMonomial_mem _ _ _), ?_⟩
    rw [awayEval_mk hc hc0 (secMonomial_mem n c hc), secEval_secMonomial]
    field_simp

end KLOS

end
