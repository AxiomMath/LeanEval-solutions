module

public import LeanEval.Ore.Lie.ExcSmall.LevSL
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Abstract transport: `v * u = b₁ * (n * b₁⁻¹ * n⁻¹)` from a hom `π : SL_n(K) → G`

Used for `levi_unip_factor`: if the unit big cell of a type-A Levi is the `π`-image of
`L * U` (unitriangular), then `π (L U)` factors via `regunip_factor_ge4`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix CFSG.LeanEval.Ore

variable {n : ℕ} {K : Type} [Field K]

@[expose] def LowerUni (L : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧ ∀ i, L i i = 1

@[expose] def UpperUni (L : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, j < i → L i j = 0) ∧ ∀ i, L i i = 1

/-- `diag(d, 1, …, 1)` -/
@[expose] def dg (hn : 2 ≤ n) (d : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (Function.update (fun _ => (1 : K)) ⟨0, by omega⟩ d)

theorem dg_mul (hn : 2 ≤ n) (a b : K) : dg hn a * dg hn b = dg hn (a * b) := by
  unfold dg
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = ⟨0, by omega⟩
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem dg_one (hn : 2 ≤ n) : dg hn (1 : K) = 1 := by
  unfold dg
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = ⟨0, by omega⟩
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem det_dg (hn : 2 ≤ n) (d : K) : (dg hn d).det = d := by
  unfold dg
  rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

theorem det_one_add_nil {N : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N) :
    (1 + N).det = 1 := by
  have hnil : IsNilpotent (-N) := hN.neg
  have h1 : (-N).charpoly = Polynomial.X ^ Fintype.card (Fin n) :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h2 := Matrix.eval_charpoly (-N) 1
  rw [h1, Polynomial.eval_pow, Polynomial.eval_X, one_pow, map_one] at h2
  rw [← h2.symm, sub_neg_eq_add]

theorem IsRegUnip.det_eq_one {B : Matrix (Fin n) (Fin n) K} (h : IsRegUnip B) : B.det = 1 := by
  have := det_one_add_nil (N := B - 1) ⟨n, h.2⟩
  simpa using this

theorem IsRegUnip.inv_of_mul {B Bi : Matrix (Fin n) (Fin n) K} (h : IsRegUnip B)
    (h1 : Bi * B = 1) (h2 : B * Bi = 1) : IsRegUnip Bi := by
  have hc : Bi - 1 = -(Bi * (B - 1)) := by rw [mul_sub, h1, mul_one]; abel
  have hcomm : Commute Bi (B - 1) :=
    Commute.sub_right (by unfold Commute SemiconjBy; rw [h1, h2]) (Commute.one_right _)
  have hpow : ∀ k : ℕ, (Bi - 1) ^ k = (-1) ^ k * (Bi ^ k * (B - 1) ^ k) := by
    intro k
    rw [hc, neg_pow, hcomm.mul_pow]
  have hBB : ∀ k : ℕ, B ^ k * Bi ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc B, h2, one_mul, ih]
  refine ⟨fun hz => h.1 ?_, ?_⟩
  · rw [hpow] at hz
    have h3 : Bi ^ (n - 1) * (B - 1) ^ (n - 1) = 0 := by
      rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) K) (n - 1) with e | e
      · rwa [e, one_mul] at hz
      · rw [e, neg_one_mul, neg_eq_zero] at hz; exact hz
    calc (B - 1) ^ (n - 1) = (B ^ (n - 1) * Bi ^ (n - 1)) * (B - 1) ^ (n - 1) := by
          rw [hBB, one_mul]
      _ = 0 := by rw [mul_assoc, h3, mul_zero]
  · rw [hpow, h.2, mul_zero, mul_zero]

theorem nil_conj {R : Type*} [Ring R] (u : Rˣ) {x : R} (h : IsNilpotent x) :
    IsNilpotent ((u : R) * x * ((u⁻¹ : Rˣ) : R)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  have key : ∀ k : ℕ, ((u : R) * x * ((u⁻¹ : Rˣ) : R)) ^ k = (u : R) * x ^ k * ((u⁻¹ : Rˣ) : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (u : R) * x ^ k * ((u⁻¹ : Rˣ) : R) * ((u : R) * x * ((u⁻¹ : Rˣ) : R))
          = (u : R) * x ^ k * (((u⁻¹ : Rˣ) : R) * (u : R)) * x * ((u⁻¹ : Rˣ) : R) := by
            simp only [mul_assoc]
        _ = _ := by rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
  rw [key, hN]; simp



theorem dg_apply_diag (hn : 2 ≤ n) (a : K) (i : Fin n) :
    dg hn a i i = if i = ⟨0, by omega⟩ then a else 1 := by
  simp [dg, Matrix.diagonal, Function.update]

/-- a regular unipotent of `SL_n` is `SL_n`-conjugate to a lower unitriangular matrix -/
theorem regunip_conj_lower (hn : 2 ≤ n) (B : Matrix.SpecialLinearGroup (Fin n) K)
    (h : IsRegUnip (B : Matrix (Fin n) (Fin n) K)) :
    ∃ S L : Matrix.SpecialLinearGroup (Fin n) K,
      LowerUni (L : Matrix (Fin n) (Fin n) K) ∧ B = S * L * S⁻¹ := by
  obtain ⟨S0, hS0, eq⟩ := regUnip_exists h
  obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det S0).1 hS0
  have h1 : dg hn ((w⁻¹ : Kˣ) : K) * dg hn (w : K) = 1 := by
    rw [dg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dg_one]
  have h2 : dg hn (w : K) * dg hn ((w⁻¹ : Kˣ) : K) = 1 := by
    rw [dg_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, dg_one]
  have hs : LowerUni (1 + shiftMat n K) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have : i.val ≠ j.val + 1 := by have := Fin.lt_def.1 hij; omega
      simp [shiftMat, Matrix.one_apply, ne_of_lt hij, this]
    · simp [shiftMat, Matrix.one_apply]
  have hdet : (1 + shiftMat n K).det = 1 := by
    rw [Matrix.det_of_lowerTriangular _ (fun i j hij => by simpa using hs.1 i j hij)]
    simp [hs.2]
  let S : Matrix.SpecialLinearGroup (Fin n) K := ⟨S0 * dg hn ((w⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, det_dg, ← hw]; simp⟩
  let L : Matrix.SpecialLinearGroup (Fin n) K := ⟨dg hn (w : K) * (1 + shiftMat n K) *
      dg hn ((w⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, Matrix.det_mul, det_dg, det_dg, hdet]; simp⟩
  refine ⟨S, L, ?_, ?_⟩
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · show (dg hn (w : K) * (1 + shiftMat n K) * dg hn ((w⁻¹ : Kˣ) : K)) i j = 0
      rw [dg, dg, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp [hs.1 i j hij]
    · show (dg hn (w : K) * (1 + shiftMat n K) * dg hn ((w⁻¹ : Kˣ) : K)) i i = 1
      rw [dg, dg, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [hs.2 i]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp
      · simp [Function.update_of_ne hi]
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    show (B : Matrix (Fin n) (Fin n) K) * (S0 * dg hn ((w⁻¹ : Kˣ) : K)) =
      S0 * dg hn ((w⁻¹ : Kˣ) : K) * (dg hn (w : K) * (1 + shiftMat n K) *
        dg hn ((w⁻¹ : Kˣ) : K))
    rw [← mul_assoc, eq]
    simp only [mul_assoc]
    rw [← mul_assoc (dg hn ((w⁻¹ : Kˣ) : K)), h1, one_mul]

/-- a unit of a `K`-algebra of finite field `K` whose `p^k`-th power is `1` is unipotent -/
theorem unit_sub_one_nilpotent {R : Type*} [Ring R] [Algebra K R] [Finite K] (b : Rˣ) {k : ℕ}
    (h : b ^ (ringChar K ^ k) = 1) : ∃ N : ℕ, ((b : R) - 1) ^ N = 0 := by
  classical
  by_cases hs : Subsingleton R
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.1 hs
    have hp : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
    have hc : CharP R (ringChar K) :=
      charP_of_injective_algebraMap (algebraMap K R).injective (ringChar K)
    haveI : CharP K (ringChar K) := ringChar.charP K
    refine ⟨ringChar K ^ k, ?_⟩
    rw [sub_pow_char_pow_of_commute (ringChar K) k (Commute.one_right (b : R)), one_pow,
      ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]

/-- a unipotent matrix has `p`-power order -/
theorem exists_pow_char_eq_one [Finite K] {B : Matrix (Fin n) (Fin n) K} (hn : 2 ≤ n)
    (h : (B - 1) ^ n = 0) (hB : IsUnit B) : ∃ k : ℕ, B ^ (ringChar K ^ k) = 1 := by
  have hp : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc : CharP (Matrix (Fin n) (Fin n) K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (Matrix (Fin n) (Fin n) K)).injective _
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n ≤ ringChar K ^ k :=
    ⟨n, (Nat.lt_pow_self hp.out.one_lt).le⟩
  refine ⟨k, ?_⟩
  have h1 : (B - 1) ^ (ringChar K ^ k) = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
    rw [he, pow_add, h, zero_mul]
  rw [sub_pow_char_pow_of_commute (ringChar K) k (Commute.one_right B), one_pow, sub_eq_zero] at h1
  exact h1

/-- the image of a regular unipotent of `SL_n(K)` in any `K`-linear representation is unipotent -/
theorem unip_image [Finite K] (hn : 2 ≤ n) {V : Type*} [AddCommGroup V] [Module K V]
    (π : Matrix.SpecialLinearGroup (Fin n) K →* (Module.End K V)ˣ)
    (B : Matrix.SpecialLinearGroup (Fin n) K) (h : IsRegUnip (B : Matrix (Fin n) (Fin n) K)) :
    ∃ N : ℕ, (((π B : (Module.End K V)ˣ) : Module.End K V) - 1) ^ N = 0 := by
  have hu : IsUnit (B : Matrix (Fin n) (Fin n) K) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [B.2]; exact isUnit_one)
  obtain ⟨k, hk⟩ := exists_pow_char_eq_one hn h.2 hu
  refine unit_sub_one_nilpotent (K := K) (π B) (k := k) ?_
  rw [← map_pow]
  have : B ^ (ringChar K ^ k) = 1 := Subtype.ext (by simpa using hk)
  rw [this, map_one]

theorem sl_pow_char_eq_one [Finite K] (hn : 2 ≤ n) {B : Matrix.SpecialLinearGroup (Fin n) K}
    (h : B = 1 ∨ IsRegUnip (B : Matrix (Fin n) (Fin n) K)) : ∃ k : ℕ, B ^ (ringChar K ^ k) = 1 := by
  rcases h with rfl | h
  · exact ⟨0, one_pow _⟩
  · have hu : IsUnit (B : Matrix (Fin n) (Fin n) K) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [B.2]; exact isUnit_one)
    obtain ⟨k, hk⟩ := exists_pow_char_eq_one hn h.2 hu
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem lu_central_eq_one (hn : 2 ≤ n) {L U : Matrix.SpecialLinearGroup (Fin n) K} (hL : LowerUni (L : Matrix (Fin n) (Fin n) K))
    (hU : UpperUni (U : Matrix (Fin n) (Fin n) K))
    (hc : L * U ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) : L * U = 1 := by
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  have h00 : ((L * U : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · rw [hL.2, hU.2, one_mul]
    · intro k _ hk
      rw [hU.1 k ⟨0, by omega⟩ (lt_of_le_of_ne (Fin.le_def.2 (Nat.zero_le _)) (Ne.symm hk)), mul_zero]
    · simp
  have hr1 : r = 1 := by
    rw [← hr] at h00
    simpa using h00
  apply Subtype.ext
  rw [← hr, hr1]
  simp

/-- the matrix part of the factorisation: `L * U = Bs * (S * E * S⁻¹)` with `Bs` trivial or a regular
unipotent and `E` the `diag(d,1,…)`-twist of `Bs⁻¹` -/
theorem lu_factor [Finite K] (hn : 2 ≤ n) (h4 : 4 ≤ Nat.card K)
    {L U : Matrix.SpecialLinearGroup (Fin n) K} (hL : LowerUni (L : Matrix (Fin n) (Fin n) K))
    (hU : UpperUni (U : Matrix (Fin n) (Fin n) K)) :
    ∃ (Bs S E : Matrix.SpecialLinearGroup (Fin n) K) (d : Kˣ),
      (Bs = 1 ∨ IsRegUnip (Bs : Matrix (Fin n) (Fin n) K)) ∧ L * U = Bs * (S * E * S⁻¹) ∧
      (E : Matrix (Fin n) (Fin n) K) * dg hn (d : K) =
        dg hn (d : K) * ((Bs⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  by_cases hA : L * U ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)
  · refine ⟨1, 1, 1, 1, Or.inl rfl, ?_, ?_⟩
    · rw [lu_central_eq_one hn hL hU hA]; simp
    · simp [dg_one]
  obtain ⟨B, C, hB, hC, hBC⟩ := regunip_factor_ge4 n hn K h4 (L * U) hA
  have hdB := IsRegUnip.det_eq_one hB
  have hdC := IsRegUnip.det_eq_one hC
  let Bs : Matrix.SpecialLinearGroup (Fin n) K := ⟨B, hdB⟩
  let Cs : Matrix.SpecialLinearGroup (Fin n) K := ⟨C, hdC⟩
  have hLU : L * U = Bs * Cs := Subtype.ext (by simpa using hBC)
  have hBiB : ((Bs⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * B = 1 := by
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
      (inv_mul_cancel Bs)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this
  have hBBi : B * ((Bs⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
      (mul_inv_cancel Bs)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this
  have hBi := IsRegUnip.inv_of_mul hB hBiB hBBi
  have hdBi := Bs⁻¹.2
  generalize hBiD : ((Bs⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = Bi
    at hBi hdBi hBiB hBBi
  obtain ⟨T, hT, hTe⟩ := regUnip_conj hBi hC
  have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT
  obtain ⟨w, hw⟩ := hTd
  have hwi : dg hn ((w⁻¹ : Kˣ) : K) * dg hn (w : K) = 1 := by
    rw [dg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dg_one]
  let S : Matrix.SpecialLinearGroup (Fin n) K := ⟨T * dg hn ((w⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, det_dg, ← hw]; simp⟩
  let E : Matrix.SpecialLinearGroup (Fin n) K := ⟨dg hn (w : K) * Bi *
      dg hn ((w⁻¹ : Kˣ) : K), by
    rw [Matrix.det_mul, Matrix.det_mul, det_dg, det_dg, hdBi]
    simp⟩
  have hE : (E : Matrix (Fin n) (Fin n) K) * dg hn (w : K) = dg hn (w : K) * Bi := by
    show dg hn (w : K) * Bi * dg hn ((w⁻¹ : Kˣ) : K) * dg hn (w : K) = _
    simp only [mul_assoc, hwi, mul_one]
  have hCS : Cs * S = S * E := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    show C * (T * dg hn ((w⁻¹ : Kˣ) : K)) = T * dg hn ((w⁻¹ : Kˣ) : K) *
      (dg hn (w : K) * Bi * dg hn ((w⁻¹ : Kˣ) : K))
    calc C * (T * dg hn ((w⁻¹ : Kˣ) : K)) = (C * T) * dg hn ((w⁻¹ : Kˣ) : K) := by
          rw [mul_assoc]
      _ = (T * Bi) * dg hn ((w⁻¹ : Kˣ) : K) := by rw [hTe]
      _ = T * (dg hn ((w⁻¹ : Kˣ) : K) * dg hn (w : K)) * Bi * dg hn ((w⁻¹ : Kˣ) : K) := by
          rw [hwi, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hCe : Cs = S * E * S⁻¹ := eq_mul_inv_of_mul_eq hCS
  refine ⟨Bs, S, E, w, Or.inr hB, ?_, by rw [hE, hBiD]⟩
  rw [hLU, hCe]

theorem levi_transport {G : Type*} [Group G] (P : Subgroup G) (Q : G → Prop) (hn : 2 ≤ n)
    [Finite K] (h4 : 4 ≤ Nat.card K) (π : Matrix.SpecialLinearGroup (Fin n) K →* G) (hP : ∀ A, π A ∈ P) (hQ1 : Q 1)
    (hQ : ∀ B : Matrix.SpecialLinearGroup (Fin n) K, IsRegUnip (B : Matrix (Fin n) (Fin n) K) → Q (π B))
    (hd : ∀ d : Kˣ, ∃ t ∈ P, ∀ A S : Matrix.SpecialLinearGroup (Fin n) K,
      (S : Matrix (Fin n) (Fin n) K) * dg hn (d : K) = dg hn (d : K) * A → π S = t * π A * t⁻¹)
    {V W : Set G} (hV : ∀ v ∈ V, ∃ L : Matrix.SpecialLinearGroup (Fin n) K, LowerUni (L : Matrix (Fin n) (Fin n) K) ∧ π L = v)
    (hW : ∀ u ∈ W, ∃ U : Matrix.SpecialLinearGroup (Fin n) K, UpperUni (U : Matrix (Fin n) (Fin n) K) ∧ π U = u)
    {v u : G} (hv : v ∈ V) (hu : u ∈ W) :
    ∃ b n : G, b ∈ P ∧ n ∈ P ∧ Q b ∧ v * u = b * (n * b⁻¹ * n⁻¹) := by
  obtain ⟨L, hL, rfl⟩ := hV v hv
  obtain ⟨U, hU, rfl⟩ := hW u hu
  obtain ⟨Bs, S, E, d, hB, hLU, hE⟩ := lu_factor hn h4 hL hU
  obtain ⟨t, htP, ht⟩ := hd d
  have hπE : π E = t * π Bs⁻¹ * t⁻¹ := ht Bs⁻¹ E hE
  refine ⟨π Bs, π S * t, hP _, (P.mul_mem (hP _) htP), ?_, ?_⟩
  · rcases hB with rfl | hB
    · simpa using hQ1
    · exact hQ Bs hB
  · rw [← map_mul, hLU, map_mul, map_mul, map_mul, hπE]
    simp only [map_inv]
    group

/-- two-component version: `π : SL_{n₁} × SL_{n₂} →* G` -/
theorem levi_transport2 {n₁ n₂ : ℕ} {G : Type*} [Group G] (P : Subgroup G) (Q : G → Prop)
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) [Finite K] (h4 : 4 ≤ Nat.card K)
    (π : Matrix.SpecialLinearGroup (Fin n₁) K × Matrix.SpecialLinearGroup (Fin n₂) K →* G)
    (hP : ∀ A, π A ∈ P)
    (hQ : ∀ (B₁ : Matrix.SpecialLinearGroup (Fin n₁) K) (B₂ : Matrix.SpecialLinearGroup (Fin n₂) K),
      (B₁ = 1 ∨ IsRegUnip (B₁ : Matrix (Fin n₁) (Fin n₁) K)) →
      (B₂ = 1 ∨ IsRegUnip (B₂ : Matrix (Fin n₂) (Fin n₂) K)) → Q (π (B₁, B₂)))
    (hd : ∀ d₁ d₂ : Kˣ, ∃ t ∈ P, ∀ A S : Matrix.SpecialLinearGroup (Fin n₁) K ×
        Matrix.SpecialLinearGroup (Fin n₂) K,
      (S.1 : Matrix (Fin n₁) (Fin n₁) K) * dg hn₁ (d₁ : K) = dg hn₁ (d₁ : K) * A.1 →
      (S.2 : Matrix (Fin n₂) (Fin n₂) K) * dg hn₂ (d₂ : K) = dg hn₂ (d₂ : K) * A.2 →
        π S = t * π A * t⁻¹)
    {V W : Set G}
    (hV : ∀ v ∈ V, ∃ L : Matrix.SpecialLinearGroup (Fin n₁) K × Matrix.SpecialLinearGroup (Fin n₂) K,
      LowerUni (L.1 : Matrix (Fin n₁) (Fin n₁) K) ∧ LowerUni (L.2 : Matrix (Fin n₂) (Fin n₂) K) ∧ π L = v)
    (hW : ∀ u ∈ W, ∃ U : Matrix.SpecialLinearGroup (Fin n₁) K × Matrix.SpecialLinearGroup (Fin n₂) K,
      UpperUni (U.1 : Matrix (Fin n₁) (Fin n₁) K) ∧ UpperUni (U.2 : Matrix (Fin n₂) (Fin n₂) K) ∧ π U = u)
    {v u : G} (hv : v ∈ V) (hu : u ∈ W) :
    ∃ b n : G, b ∈ P ∧ n ∈ P ∧ Q b ∧ v * u = b * (n * b⁻¹ * n⁻¹) := by
  obtain ⟨L, hL1, hL2, rfl⟩ := hV v hv
  obtain ⟨U, hU1, hU2, rfl⟩ := hW u hu
  obtain ⟨B₁, S₁, E₁, d₁, hB₁, hLU₁, hE₁⟩ := lu_factor hn₁ h4 hL1 hU1
  obtain ⟨B₂, S₂, E₂, d₂, hB₂, hLU₂, hE₂⟩ := lu_factor hn₂ h4 hL2 hU2
  obtain ⟨t, htP, ht⟩ := hd d₁ d₂
  have hπE : π (E₁, E₂) = t * π (B₁, B₂)⁻¹ * t⁻¹ := ht (B₁, B₂)⁻¹ (E₁, E₂) hE₁ hE₂
  refine ⟨π (B₁, B₂), π (S₁, S₂) * t, hP _, (P.mul_mem (hP _) htP), hQ B₁ B₂ hB₁ hB₂, ?_⟩
  have : (L * U : _ × _) = (B₁, B₂) * ((S₁, S₂) * (E₁, E₂) * (S₁, S₂)⁻¹) := by
    refine Prod.ext ?_ ?_
    · simpa using hLU₁
    · simpa using hLU₂
  rw [← map_mul, this, map_mul, map_mul, map_mul, hπE]
  simp only [map_inv]
  group

end CFSG.LeanEval.Ore.ExcSmall
