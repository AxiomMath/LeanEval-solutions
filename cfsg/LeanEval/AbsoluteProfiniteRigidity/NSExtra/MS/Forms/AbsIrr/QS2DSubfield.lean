module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DList
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DDescent
public import CFSG.Dihedral.Glauberman.DicksonMaxUp
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import CFSG.GH74.Uniqueness.Bender.Dickson
public import CFSG.ClassicalInvolution.Phan.PhanS9O3Num

/-! # `qs_two_dim_dickson`, step 3: the `PSL_2(GF(p^m))` case

Step 3 of the Dickson classification `qs_two_dim_dickson` (node 11 of `BLUEPRINT-AbsIrr.md`,
case B5 with `m = 2`).  If a quasisimple absolutely irreducible `T ≤ SL_2(F)` has image in `PSL_2(F)`
isomorphic to `PSL_2(GF(p^m))`, then all traces of `T` satisfy `t ^ (p ^ m) = t` (`qs_trace_pow_eq`,
via eigenvalue considerations `pow_card_cases`, `exists_eigen_of_pow_eq_one`, and the orders
computed in `qs_card`), so the trace field is contained in the subfield `K` of order `p ^ m`; then
the trace-field descent (`exists_conj_mem_sl2Sub` in `QS2DDescent.lean`) conjugates `T` into
`SL_2(K)` and a cardinality comparison gives equality.

## Main results

* `qs_psl2_subfield` : `T` is `GL_2(F)`-conjugate to `SL_2(K)` for a subfield `K` of order `p ^ m`.
* `qs_trace_pow_eq`, `qs_card` : traces of `T` are fixed by `x ↦ x ^ (p ^ m)`; `|T|` is computed.
* `sl2_sq`, `center_sl2`, `sl2_involution_central` : basic facts on `SL_2(F)`.
* `card_le_of_pow_eq` : at most `q` solutions of `x ^ q = x` in a field.

## References

* Dickson, *Linear groups* (1901); Huppert, *Endliche Gruppen I*, II.8.27.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS
open CFSG.BenderSuzuki.MatrixGroups
open scoped Pointwise

variable {F : Type} [Field F]

/-- A finite set of solutions of `x ^ q = x` in a field has at most `q` elements. -/
theorem card_le_of_pow_eq {F : Type} [Field F] {q : ℕ} (hq : 1 < q) (Z : Finset F)
    (h : ∀ x ∈ Z, x ^ q = x) : Z.card ≤ q := by
  classical
  have hdeg : (Polynomial.X ^ q - Polynomial.X : Polynomial F).natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hne : (Polynomial.X ^ q - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0; rw [h0] at hdeg; simp at hdeg; omega
  have := Polynomial.card_le_degree_of_subset_roots (p := (Polynomial.X ^ q - Polynomial.X : Polynomial F))
    (Z := Z) (by
      intro x hx
      rw [Polynomial.mem_roots hne]
      simp [h x hx])
  rwa [hdeg] at this

/-- `l ^ q ∈ {l, l⁻¹}` for an element `l` with `l ^ (2n) = 1`, `n` constrained as the orders of
elements of `PSL_2(p ^ m)`. -/
theorem pow_card_cases {Ω : Type*} [Field Ω] {p m n : ℕ} [Fact p.Prime] [CharP Ω p] (hm : 0 < m)
    (l : Ω) (hl : l ≠ 0) (h : l ^ (2 * n) = 1)
    (hn : n ∣ p ∨ n ∣ (p ^ m - 1) / Nat.gcd (p ^ m - 1) 2 ∨
      n ∣ (p ^ m + 1) / Nat.gcd (p ^ m - 1) 2) :
    l ^ (p ^ m) = l ∨ l ^ (p ^ m) = l⁻¹ := by
  have hpr := (Fact.out : p.Prime)
  have hq1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hpr.pos
  -- the case `l ^ 2 = 1`
  have key2 : l ^ 2 = 1 → l ^ (p ^ m) = l := by
    intro h2
    rcases sq_eq_one_iff.1 h2 with rfl | rfl
    · simp
    · by_cases hp2 : p = 2
      · subst hp2
        have : (-1 : Ω) = 1 := CharTwo.neg_eq 1
        rw [this]; simp
      · have : Odd (p ^ m) := (hpr.odd_of_ne_two hp2).pow
        rw [this.neg_one_pow]
  have hqodd : p ≠ 2 → Odd (p ^ m) := fun hp2 => (hpr.odd_of_ne_two hp2).pow
  -- generic transfer
  have fromM1 : ∀ k, (p ^ m - 1) = 2 * n * k → l ^ (p ^ m) = l := by
    intro k hk
    have : l ^ (p ^ m - 1) = 1 := by rw [hk, pow_mul, h, one_pow]
    calc l ^ (p ^ m) = l ^ (p ^ m - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
      _ = l := by rw [pow_succ, this, one_mul]
  have fromP1 : ∀ k, (p ^ m + 1) = 2 * n * k → l ^ (p ^ m) = l⁻¹ := by
    intro k hk
    have : l ^ (p ^ m + 1) = 1 := by rw [hk, pow_mul, h, one_pow]
    rw [pow_succ] at this
    exact eq_inv_of_mul_eq_one_left this
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨r, hr⟩ : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
    have hodd : Odd (2 ^ m - 1) := ⟨r - 1, by omega⟩
    have hgcd : Nat.gcd (2 ^ m - 1) 2 = 1 := Nat.coprime_two_right.2 hodd
    have hln : l ^ n = 1 := by
      have h' : (l ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact h
      rcases sq_eq_one_iff.1 h' with h1 | h1
      · exact h1
      · rw [h1]; exact CharTwo.neg_eq 1
    rw [hgcd, Nat.div_one, Nat.div_one] at hn
    rcases hn with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      apply key2
      rw [hk, pow_mul, hln, one_pow]
    · left
      have : l ^ (2 ^ m - 1) = 1 := by rw [hk, pow_mul, hln, one_pow]
      calc l ^ (2 ^ m) = l ^ (2 ^ m - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
        _ = l := by rw [pow_succ, this, one_mul]
    · right
      have : l ^ (2 ^ m + 1) = 1 := by rw [hk, pow_mul, hln, one_pow]
      rw [pow_succ] at this
      exact eq_inv_of_mul_eq_one_left this
  · have hodd := hqodd hp2
    obtain ⟨r, hr⟩ := hodd
    have hgcd : Nat.gcd (p ^ m - 1) 2 = 2 := Nat.gcd_eq_right ⟨r, by omega⟩
    rw [hgcd] at hn
    rcases hn with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      apply key2
      have h1 : l ^ (2 * p) = 1 := by
        have : l ^ (2 * p) = (l ^ (2 * n)) ^ k := by rw [← pow_mul]; congr 1; rw [hk]; ring
        rw [this, h, one_pow]
      have h2 : (l ^ 2 - 1) ^ p = 0 := by
        rw [sub_pow_char, ← pow_mul, h1]; simp
      exact sub_eq_zero.1 (pow_eq_zero_iff hpr.ne_zero |>.1 h2)
    · left
      have e : 2 * n * k = 2 * (n * k) := by ring
      exact fromM1 k (by omega)
    · right
      have e : 2 * n * k = 2 * (n * k) := by ring
      exact fromP1 k (by omega)

/-- If `g ∈ SL_2(F)` has `g ^ N = 1`, then over the algebraic closure there is `l` with
`l ^ N = 1` and `tr g = l + l⁻¹`. -/
theorem exists_eigen_of_pow_eq_one (g : SpecialLinearGroup (Fin 2) F)
    (N : ℕ) (hN : g ^ N = 1) :
    ∃ l : AlgebraicClosure F, l ^ N = 1 ∧
      algebraMap F (AlgebraicClosure F) (g : Matrix (Fin 2) (Fin 2) F).trace = l + l⁻¹ := by
  set Ω := AlgebraicClosure F
  set A : Matrix (Fin 2) (Fin 2) Ω := (algebraMap F Ω).mapMatrix (g : Matrix (Fin 2) (Fin 2) F)
    with hA
  have hdet : A.det = 1 := by
    rw [hA, ← RingHom.map_det, g.2, map_one]
  have htr : A.trace = algebraMap F Ω (g : Matrix (Fin 2) (Fin 2) F).trace := by
    simp [hA, Matrix.trace_fin_two]
  have hpoly : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + 1 : Polynomial Ω).degree
      ≠ 0 := by
    have : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + 1 : Polynomial Ω).degree = 2 := by
      compute_degree!
    rw [this]; norm_num
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root _ hpoly
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hl
  have hl0 : l ≠ 0 := by
    rintro rfl; simp at hl
  have hM : (l • (1 : Matrix (Fin 2) (Fin 2) Ω) - A).det = 0 := by
    rw [Matrix.det_fin_two]
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace_fin_two] at htr
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, smul_eq_mul]
    simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, one_ne_zero,
      zero_sub, mul_one, zero_ne_one] 
    have hl' := hl
    rw [Matrix.trace_fin_two] at hl'
    linear_combination hl' + hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  have hAv : A *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = l ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
      rw [mul_comm]
  have hANp : A ^ N = 1 := by
    have : (g : Matrix (Fin 2) (Fin 2) F) ^ N = 1 := by
      have := congrArg (fun x : SpecialLinearGroup (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F)) hN
      simpa [SpecialLinearGroup.coe_pow] using this
    rw [hA, ← map_pow, this, map_one]
  refine ⟨l, ?_, ?_⟩
  · have h1 := hpow N
    rw [hANp, Matrix.one_mulVec] at h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have h2 : (l ^ N - 1) * v i = 0 := by rw [sub_mul, one_mul]; exact sub_eq_zero.2 this.symm
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hi)
  · rw [← htr]
    have h1 : l * (A.trace - l) = 1 := by linear_combination -hl
    rw [inv_eq_of_mul_eq_one_right h1]; ring

/-- If a quasisimple `T ≤ SL_2(F)` has image in `PSL_2(F)` isomorphic to `PSL_2(GF(p^m))`, then every trace of an element of `T` is fixed by `x ↦ x ^ (p ^ m)` (so lies in the subfield of order `p ^ m`). -/
theorem qs_trace_pow_eq [Finite F] {p f m : ℕ} [Fact p.Prime]
    (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hF : Nat.card F = p ^ f) (hm : 0 < m)
    (e : qsImage T ≃* PSL2MatrixGroup (GaloisField p m)) :
    ∀ t ∈ T, ((t : Matrix (Fin 2) (Fin 2) F).trace) ^ (p ^ m) = (t : Matrix (Fin 2) (Fin 2) F).trace := by
  classical
  intro t ht
  haveI : Fintype F := Fintype.ofFinite F
  haveI : CharP F p := charP_of_card_eq_prime_pow (by simpa using hF)
  have hpr := (Fact.out : p.Prime)
  let x : qsImage T := ⟨QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)) t,
    Subgroup.mem_map_of_mem _ ht⟩
  set n := orderOf (e x) with hn
  have hGF : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm.ne'
  have hcases := CFSG.Glauberman.Dickson.psl2_orderOf_dvd hGF (e x)
  rw [hGF] at hcases
  have hnx : n = orderOf (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)) t) := by
    rw [hn, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe x]
  have hz : t ^ n ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    have : (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)) t) ^ n = 1 := by
      rw [hnx]; exact pow_orderOf_eq_one _
    rw [← map_pow] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have h2n : t ^ (2 * n) = 1 := by
    obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
    simp only [Fintype.card_fin] at hr
    rw [mul_comm, pow_mul]
    have h3 : (t ^ n * t ^ n).1 = (1 : SpecialLinearGroup (Fin 2) F).1 := by
      show (t ^ n).1 * (t ^ n).1 = 1
      rw [← hrz, ← map_mul, ← sq, hr, map_one]
    ext i j
    rw [sq]
    exact congrFun (congrFun h3 i) j

  obtain ⟨l, hl, htr⟩ := exists_eigen_of_pow_eq_one t (2 * n) h2n
  have hn0 : 0 < n := orderOf_pos _
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hl
    exact zero_ne_one hl
  have hlc := pow_card_cases (Ω := AlgebraicClosure F) hm l hl0 hl hcases
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_pow, htr, add_pow_char_pow]
  rcases hlc with h | h
  · rw [h, inv_pow, h]
  · rw [h, inv_pow, h, inv_inv, add_comm]

/-- Cayley–Hamilton for `SL_2`: `g² = tr(g) g - 1`. -/
theorem sl2_sq (g : SpecialLinearGroup (Fin 2) F) :
    (g : Matrix (Fin 2) (Fin 2) F) * g = (g : Matrix (Fin 2) (Fin 2) F).trace • (g : Matrix (Fin 2) (Fin 2) F) - 1 := by
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination hdet | linear_combination (-1) * hdet |
      linear_combination (-2) * hdet | linear_combination 2 * hdet

/-- A central element of `SL_2(F)` is a scalar `r` with `r ^ 2 = 1`. -/
theorem center_sl2 {z : SpecialLinearGroup (Fin 2) F}
    (hz : z ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :
    ∃ r : F, r ^ 2 = 1 ∧ Matrix.scalar (Fin 2) r = (z : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  exact ⟨r, by simpa using hr, h⟩

/-- In odd characteristic, an involution of `SL_2(F)` is central. -/
theorem sl2_involution_central (h2 : (2 : F) ≠ 0) {t : SpecialLinearGroup (Fin 2) F}
    (ht : t * t = 1) : t ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
  have hm : (t : Matrix (Fin 2) (Fin 2) F) * t = 1 := by
    have := congrArg (fun x : SpecialLinearGroup (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F)) ht
    simpa using this
  have hcay := sl2_sq t
  rw [hm] at hcay
  set a : F := (t : Matrix (Fin 2) (Fin 2) F).trace
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_sub] at hcay
    have := congrFun (congrFun hcay 0) 0
    simp at this
    exact h2 (by linear_combination this)
  have h3 : a • (t : Matrix (Fin 2) (Fin 2) F) = 1 + 1 := (eq_sub_iff_add_eq.1 hcay).symm
  have ht' : Matrix.scalar (Fin 2) (a⁻¹ * 2) = (t : Matrix (Fin 2) (Fin 2) F) := by
    calc Matrix.scalar (Fin 2) (a⁻¹ * 2) = a⁻¹ • (1 + 1 : Matrix (Fin 2) (Fin 2) F) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> first | ring1 | exact Or.inl one_add_one_eq_two.symm
      _ = (t : Matrix (Fin 2) (Fin 2) F) := by
          rw [← h3, smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨a⁻¹ * 2, ?_, ht'⟩
  have := t.2
  rw [← ht'] at this
  simpa using this

/-- The order of `T`. -/
theorem qs_card [Finite F] {p f m : ℕ} [Fact p.Prime]
    (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hF : Nat.card F = p ^ f) (hm : 0 < m)
    (e : qsImage T ≃* PSL2MatrixGroup (GaloisField p m)) :
    Nat.card T = p ^ m * ((p ^ m) ^ 2 - 1) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  haveI : CharP F p := charP_of_card_eq_prime_pow (by simpa using hF)
  have hpr := (Fact.out : p.Prime)
  let Z := Subgroup.center (SpecialLinearGroup (Fin 2) F)
  let φ : T →* PSL2MatrixGroup F := (QuotientGroup.mk' Z).comp T.subtype
  have hrange : φ.range = qsImage T := by
    ext x
    simp only [φ, MonoidHom.mem_range, qsImage, Subgroup.mem_map]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hrc : Nat.card φ.range = Nat.card (PSL2MatrixGroup (GaloisField p m)) := by
    rw [hrange]; exact Nat.card_congr e.toEquiv
  have hker : ∀ t : T, t ∈ φ.ker ↔ (t : SpecialLinearGroup (Fin 2) F) ∈ Z := by
    intro t
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have key := Subgroup.card_ker_mul_card_range φ
  rw [hrc] at key
  rw [← key]
  by_cases hp2 : p = 2
  · subst hp2
    have hbot : φ.ker = ⊥ := by
      rw [eq_bot_iff]
      intro t ht
      obtain ⟨r, hr, hrz⟩ := center_sl2 ((hker t).1 ht)
      have hr1 : r = 1 := by
        rcases sq_eq_one_iff.1 hr with h | h
        · exact h
        · rw [h]; exact CharTwo.neg_eq 1
      subst hr1
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
      have := congrFun (congrFun hrz i) j
      simpa using this.symm
    rw [hbot, Subgroup.card_bot, one_mul]
    exact CFSG.GH74.Uniqueness.Bender.card_psl2_even m hm
  · have hodd : Odd (p ^ m) := (hpr.odd_of_ne_two hp2).pow
    have h2F : (2 : F) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff F p] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 this)
    have hcardP : Nat.card (PSL2MatrixGroup (GaloisField p m)) = p ^ m * ((p ^ m) ^ 2 - 1) / 2 :=
      by
        have h := CFSG.Glauberman.Dickson.MaxUp.card_psl2_galoisField (p := p) hp2 hm.ne'
        rwa [mul_comm 2 m, pow_mul] at h
    -- an element of order 2 in the image
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
    have hq2 : (p ^ m) ^ 2 - 1 = 8 * j := by
      have : (p ^ m) ^ 2 = 8 * j + 1 := by rw [hk]; nlinarith [hj]
      omega
    have hcardP' : Nat.card (PSL2MatrixGroup (GaloisField p m)) = 4 * (p ^ m) * j := by
      rw [hcardP, hq2]
      have : p ^ m * (8 * j) = 2 * (4 * p ^ m * j) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := PSL2MatrixGroup (GaloisField p m)) 2
      (by rw [hcardP']; exact ⟨2 * p ^ m * j, by ring⟩)
    obtain ⟨t, ht, hty⟩ := (e.symm x).2
    have hot : orderOf (QuotientGroup.mk' Z t) = 2 := by
      rw [hty, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]; exact hx
    have htt : t * t ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, ← sq]
      have := pow_orderOf_eq_one (QuotientGroup.mk' Z t)
      rw [hot] at this
      simpa using this
    have htt1 : t * t ≠ 1 := by
      intro h1
      have hc := sl2_involution_central h2F h1
      have : QuotientGroup.mk' Z t = 1 := (QuotientGroup.eq_one_iff _).2 hc
      rw [this, orderOf_one] at hot
      omega
    let z0 : T := ⟨t * t, T.mul_mem ht ht⟩
    have hz0 : z0 ∈ φ.ker := (hker z0).2 htt
    have hz0' : z0 ≠ 1 := fun h => htt1 (congrArg Subtype.val h)
    -- the kernel has exactly two elements
    have hkerc : Nat.card φ.ker = 2 := by
      rw [Nat.card_eq_two_iff]
      refine ⟨1, ⟨z0, hz0⟩, fun h => hz0' (by simpa using (congrArg Subtype.val h).symm), ?_⟩
      ext k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      obtain ⟨r', hr', hrz'⟩ := center_sl2 ((hker k.1).1 k.2)
      obtain ⟨r, hr, hrz⟩ := center_sl2 ((hker z0).1 hz0)
      have hr1 : r ≠ 1 := by
        rintro rfl
        apply htt1
        apply Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
        have := congrFun (congrFun hrz i) j
        have h5 : (z0 : SpecialLinearGroup (Fin 2) F) i j = (1 : SpecialLinearGroup (Fin 2) F) i j := by
          simpa using this.symm
        exact h5
      have hrm : r = -1 := (sq_eq_one_iff.1 hr).resolve_left hr1
      rcases sq_eq_one_iff.1 hr' with h | h
      · left
        subst h
        apply Subtype.ext
        apply Subtype.ext
        apply Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
        have := congrFun (congrFun hrz' i) j
        simpa using this.symm
      · right
        subst h
        apply Subtype.ext
        apply Subtype.ext
        apply Matrix.SpecialLinearGroup.ext _ _ (fun i j => ?_)
        have h1 := congrFun (congrFun hrz' i) j
        have h2 := congrFun (congrFun hrz i) j
        rw [hrm] at h2
        exact h1.symm.trans h2
    rw [hkerc, hcardP', hq2]
    ring

/-- If a quasisimple absolutely irreducible `T ≤ SL_2(F)` (`|F| = p ^ f`) has image in `PSL_2(F)`
isomorphic to `PSL_2(GF(p^m))`, then `T` is `GL_2(F)`-conjugate to `SL_2(K)` for the subfield
`K` of order `p ^ m`.  Proof idea (Huppert II.8.27 / Dickson): a Sylow `p`-subgroup `P` of `T` has
order `p^m` and, after conjugation, is `{[[1,a],[0,1]] : a ∈ A}` for an additive subgroup `A`;
the torus of `N_T(P)` acts on `A` by squares, forcing `A = c·K`, and `T = ⟨P, P^w⟩` is then
conjugate to `SL_2(K)`.  (Small cases `m = 1`, `p ≤ 3`, `p^m = 4` need care.) -/
theorem qs_psl2_subfield [Finite F] {p f m : ℕ} [Fact p.Prime]
    (T : Subgroup (SpecialLinearGroup (Fin 2) F)) (hT : T ∈ QS F 2)
    (hF : Nat.card F = p ^ f) (hm : 0 < m) (hmf : m ∣ f)
    (e : qsImage T ≃* PSL2MatrixGroup (GaloisField p m)) :
    ∃ K : Subfield F, glClass T = glClass (sl2Sub K) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  haveI : CharP F p := charP_of_card_eq_prime_pow (by simpa using hF)
  haveI : ExpChar F p := ExpChar.prime (Fact.out)
  have hpr := (Fact.out : p.Prime)
  set q := p ^ m with hqdef
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ hpr.pos
  -- the trace field, contained in the fixed field of `x ↦ x ^ q`
  let S : Subfield F := (iterateFrobenius F p m).eqLocusField (RingHom.id F)
  let K : Subfield F := Subfield.closure {x | ∃ t ∈ T, (t : Matrix (Fin 2) (Fin 2) F).trace = x}
  have hKtr : ∀ t ∈ T, (t : Matrix (Fin 2) (Fin 2) F).trace ∈ K := fun t ht =>
    Subfield.subset_closure ⟨t, ht, rfl⟩
  have hKS : K ≤ S := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact qs_trace_pow_eq T hF hm e t ht
  have hKcard : Nat.card K ≤ q := by
    have h := card_le_of_pow_eq (F := F) (q := q) (Nat.one_lt_pow hm.ne' hpr.one_lt)
      ((Finset.univ : Finset K).map ⟨Subtype.val, Subtype.val_injective⟩) (by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
        obtain ⟨y, rfl⟩ := hx
        have := hKS y.2
        simpa [S, RingHom.mem_eqLocusField, iterateFrobenius_def, hqdef] using this)
    simpa [Nat.card_eq_fintype_card] using h
  obtain ⟨g, hg⟩ := exists_conj_mem_sl2Sub T hT.2 K hKtr
  let tG : SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F := Matrix.SpecialLinearGroup.toGL
  have htG : Function.Injective tG := Matrix.SpecialLinearGroup.toGL_injective
  let Tg : Subgroup (GL (Fin 2) F) := (T.map tG).map (MulAut.conj g).toMonoidHom
  let T' : Subgroup (SpecialLinearGroup (Fin 2) F) := Tg.comap tG
  have hmem : ∀ s, s ∈ T' ↔ ∃ t ∈ T, tG s = g * tG t * g⁻¹ := by
    intro s
    simp only [T', Tg, Subgroup.mem_comap, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ht, by simpa using h.symm⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by simpa using h.symm⟩
  have hT'le : T' ≤ sl2Sub K := by
    intro s hs
    obtain ⟨t, ht, h⟩ := (hmem s).1 hs
    obtain ⟨s', hs', h'⟩ := hg t ht
    have : s = s' := htG (h.trans h'.symm)
    exact this ▸ hs'
  have hmap : T'.map tG = Tg := by
    ext x
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hx
      have hx' := hx
      simp only [Tg, Subgroup.mem_map] at hx'
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hx'
      obtain ⟨s', _, h'⟩ := hg t ht
      refine ⟨s', ?_, ?_⟩
      · exact (hmem s').2 ⟨t, ht, h'⟩
      · simpa using h'
  have hcard : Nat.card T' = Nat.card T := by
    rw [← Subgroup.card_map_of_injective htG, hmap,
      Subgroup.card_map_of_injective (MulAut.conj g).injective,
      Subgroup.card_map_of_injective htG]
  have hsl : Nat.card (sl2Sub K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
    unfold sl2Sub
    rw [Subgroup.card_map_of_injective, Subgroup.card_top, CFSG.ClassicalInvolution.PhanB3.S.card_specialLinear_two]
    intro a b h
    ext i j
    have := congrArg (fun x : SpecialLinearGroup (Fin 2) F => (x : Matrix (Fin 2) (Fin 2) F) i j) h
    simpa using this
  have hle : Nat.card (sl2Sub K) ≤ Nat.card T' := by
    rw [hcard, qs_card T hF hm e, hsl]
    exact Nat.mul_le_mul hKcard (Nat.sub_le_sub_right (Nat.pow_le_pow_left hKcard 2) 1)
  have heq : T' = sl2Sub K := Subgroup.eq_of_le_of_card_ge hT'le hle
  refine ⟨K, ?_⟩
  rw [← heq]
  unfold glClass
  symm
  refine Quotient.sound (MulAction.orbitRel_apply.2 ⟨ConjAct.toConjAct g, ?_⟩)
  rw [hmap]
  ext x
  simp [Tg, Subgroup.pointwise_smul_def, Subgroup.mem_map, ConjAct.smul_def]
  exact Iff.rfl

end NikolovSegal.MS.Forms.AbsIrr
