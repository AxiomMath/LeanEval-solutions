module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.StepD
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.GaloisInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ExpPoly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PointCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import Mathlib.NumberTheory.MulChar.Duality
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerPointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CoverRelationChi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E ASSEMBLY: the Euler characteristic of every Kummer sheaf on `X'` is `2` (notes/CS-E3.md §2)

For a tuple `cs : Fin 5 → MulChar (ZMod p) ℂ`, `HasTotalMult (kummerSum cs) v` says that
`n ↦ kummerSum cs n` admits an exponential-polynomial representation of total multiplicity `v` (well
defined by `hasTotalMult_unique`).  Given existence of representations for all tuples (hypothesis
`hex`, discharged by `exists_expPoly_kummerSum` in `EulerAssembly.lean`), the function
`E cs := total multiplicity` on the additive group `Additive (Fin 5 → MulChar (ZMod p) ℂ)` satisfies
the three hypotheses of `euler_eq_two_of_galois_cover` (Step D):
* base `E 1 = 2` (proved here: `kummerSum 1 n = (pⁿ-2)(pⁿ-3)`);
* Galois invariance `E (cs ^ u) = E cs` (glue lemma `hasTotalMult_pow_of_coprime`, from
  Euler/GaloisInvariance);
* the cover relation (glue lemma `cover_relation`, from Steps A and C: Euler/KummerCount,
  KummerCover, CoverMultiplicativity, ChiPointCount).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- `S : ℕ → ℂ` is an exponential polynomial (for `n ≥ 1`, nonzero exponents) with **integer**
coefficients (multiplicities) of total multiplicity `v`.  Integrality is what makes the total
multiplicity invariant under Galois conjugation (`hasTotalMult_pow_of_coprime`). -/
def HasTotalMult (S : ℕ → ℂ) (v : ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℤ) (a : κ → ℂ), (∀ k, a k ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n → S n = ∑ k, (c k : ℂ) * a k ^ n) ∧ ∑ k, (c k : ℂ) = v

/-- Two exponential-polynomial representations of the same sequence have the same total
multiplicity. -/
theorem sum_eq_of_rep {κ κ' : Type} [Fintype κ] [Fintype κ'] (c a : κ → ℂ) (c' a' : κ' → ℂ)
    (ha : ∀ k, a k ≠ 0) (ha' : ∀ k, a' k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ k, c k * a k ^ n = ∑ k, c' k * a' k ^ n) : ∑ k, c k = ∑ k, c' k := by
  classical
  set T : Finset ℂ := Finset.univ.image a ∪ Finset.univ.image a' with hT
  have h1 : ∑ k, c k = ∑ v ∈ T, ∑ k ∈ Finset.univ.filter (fun k => a k = v), c k :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := a)
      (fun k _ => by simp [hT]) c).symm
  have h2 : ∑ k, c' k = ∑ v ∈ T, ∑ k ∈ Finset.univ.filter (fun k => a' k = v), c' k :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := a')
      (fun k _ => by simp [hT]) c').symm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun v hv => expPoly_coeff_eq c a c' a' h v ?_
  all_goals
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ha k
    · exact ha' k

/-- Any (complex) representation of `S` computes the total multiplicity. -/
theorem HasTotalMult.sum_eq {S : ℕ → ℂ} {v : ℂ} (h : HasTotalMult S v) {κ : Type} [Fintype κ]
    (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0) (hS : ∀ n : ℕ, 1 ≤ n → S n = ∑ k, c k * a k ^ n) :
    ∑ k, c k = v := by
  obtain ⟨κ', _, c', a', ha', hS', rfl⟩ := h
  exact sum_eq_of_rep c a (fun k => (c' k : ℂ)) a' ha ha' fun n hn => (hS n hn).symm.trans
    (hS' n hn)

theorem hasTotalMult_unique {S : ℕ → ℂ} {v v' : ℂ} (h : HasTotalMult S v) (h' : HasTotalMult S v') :
    v = v' := by
  obtain ⟨κ, _, c, a, ha, hS, rfl⟩ := h
  exact h'.sum_eq (fun k => (c k : ℂ)) a ha hS

/-- Existence of a representation with integer coefficients gives a total multiplicity. -/
theorem hasTotalMult_of_rep {S : ℕ → ℂ} (T : Finset ℂ) (m : ℂ → ℂ) (hT : ∀ x ∈ T, x ≠ 0)
    (hm : ∀ x, ∃ z : ℤ, m x = z)
    (h : ∀ n : ℕ, 1 ≤ n → S n = ∑ x ∈ T, m x * x ^ n) : HasTotalMult S (∑ x ∈ T, m x) := by
  choose z hz using hm
  refine ⟨T, inferInstance, fun x => z x, fun x => (x : ℂ), fun x => hT x x.2, fun n hn => ?_, ?_⟩
  · rw [h n hn]; simp only [← hz]; exact (Finset.sum_coe_sort T fun x => m x * x ^ n).symm
  · simp only [← hz]; exact Finset.sum_coe_sort T m

/-! ### Base case -/

/-- `kummerSum 1 n = (pⁿ-2)(pⁿ-3)`. -/
theorem kummerSum_one (n : ℕ) (hn : 1 ≤ n) :
    kummerSum (1 : Fin 5 → MulChar (ZMod p) ℂ) n = ((p : ℂ) ^ n - 2) * ((p : ℂ) ^ n - 3) := by
  classical
  have hf : ∀ y : GaloisField p n, (1 : MulChar (GaloisField p n) ℂ) y = if y ≠ 0 then 1
    else 0 := by
    intro y
    by_cases h : y = 0
    · simp [h, MulChar.map_zero]
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.2 h)]; simp [h]
  have hcard : Fintype.card (GaloisField p n) = p ^ n :=
    (Fintype.card_eq_nat_card).trans (GaloisField.card p n (by omega))
  have h1 := card_arrangement_complement (K := GaloisField p n)
  rw [hcard] at h1
  simp only [kummerSum, liftChar_one, Pi.one_apply, hf]
  have hpt : ∀ x : GaloisField p n × GaloisField p n,
      (∏ i : Fin 5, if unitFactor x i ≠ 0 then (1 : ℂ) else 0) =
      if x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0 then 1 else 0 := by
    intro x
    simp only [Fin.prod_univ_five, unitFactor, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ne_eq, mul_eq_zero, not_or, sub_eq_zero]
    by_cases h1 : x.1 = 0 <;> by_cases h2 : x.1 = 1 <;> by_cases h3 : x.2 = 0 <;>
      by_cases h4 : x.2 = 1 <;> by_cases h5 : x.1 * x.2 = 1 <;>
        simp [h1, h2, h3, h4, h5, eq_comm (a := (1 : GaloisField p n))]
  simp only [hpt, Finset.sum_boole]
  have := congrArg (Int.cast : ℤ → ℂ) h1
  push_cast at this
  exact_mod_cast this

theorem hasTotalMult_kummerSum_one : HasTotalMult (kummerSum
    (1 : Fin 5 → MulChar (ZMod p) ℂ)) 2 := by
  have hq : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨Fin 3, inferInstance, ![1, -5, 6], ![(p : ℂ) ^ 2, (p : ℂ), 1],
    fun x => by fin_cases x <;> simp [hq], fun n hn => ?_, ?_⟩
  · rw [kummerSum_one n hn, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    ring
  · rw [Fin.sum_univ_three]; simp; norm_num

/-! ### Glue lemmas (Steps A–C) -/

theorem mulChar_apply_pow_card_sub_one (χ : MulChar (ZMod p) ℂ) {z : ZMod p} (hz : z ≠ 0) :
    χ z ^ (p - 1) = 1 := by
  rw [← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]

/-- The values of a lifted character are `0` or `(p-1)`-th roots of unity. -/
theorem liftChar_zero_or (χ : MulChar (ZMod p) ℂ) (n : ℕ) (y : GaloisField p n) :
    liftChar χ n y = 0 ∨ liftChar χ n y ^ (p - 1) = 1 := by
  by_cases hy : y = 0
  · left; subst hy; exact MulChar.map_zero _
  · right
    have := liftChar_apply_unit χ n (Units.mk0 y hy)
    simp only [Units.val_mk0] at this
    rw [this]
    apply mulChar_apply_pow_card_sub_one
    rw [Ne, Algebra.norm_eq_zero_iff]; exact hy

theorem tuple_pow_card_sub_one (cs : Fin 5 → MulChar (ZMod p) ℂ) : cs ^ (p - 1) = 1 := by
  funext i
  ext a
  rw [Pi.pow_apply, MulChar.pow_apply_coe, Pi.one_apply, MulChar.one_apply_coe]
  exact mulChar_apply_pow_card_sub_one _ a.ne_zero

/-- `u` coprime to `M ∣ N` lifts to `u' ≠ 0` coprime to `N`, congruent to `u` modulo `M`. -/
theorem exists_coprime_lift (M N u : ℕ) [NeZero N] (hMN : M ∣ N) (hu : Nat.Coprime u M) :
    ∃ u' : ℕ, u' ≠ 0 ∧ Nat.Coprime u' N ∧ u' ≡ u [MOD M] := by
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hMN (ZMod.unitOfCoprime u hu)
  refine ⟨(w : ZMod N).val + N, by have := NeZero.pos N; omega, ?_, ?_⟩
  · exact Nat.coprime_add_self_left.2 (ZMod.val_coe_unit_coprime w)
  · rw [← ZMod.natCast_eq_natCast_iff]
    have h1 : (((w : ZMod N).val : ℕ) : ZMod M) = (u : ZMod M) := by
      have := congrArg Units.val hw
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe,
        ZMod.coe_unitOfCoprime] at this
      calc (((w : ZMod N).val : ℕ) : ZMod M)
          = ZMod.castHom hMN (ZMod M) ((((w : ZMod N).val : ℕ) : ZMod N)) := by simp
        _ = (u : ZMod M) := by rw [ZMod.natCast_zmod_val]; exact this
    have h2 : ((N : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff N M).2 hMN
    push_cast
    rw [h1, h2, add_zero]

/-- **Galois equivariance of `kummerSum`**: for `σ : K →+* ℂ` with `σ x = x ^ u` on `(p-1)`-th roots
of unity, `kummerSum cs n ∈ K` and `σ (kummerSum cs n) = kummerSum (cs ^ u) n`. -/
theorem kummerSum_pow_eq_hom (K : Subfield ℂ) (σ : K →+* ℂ) (u : ℕ)
    (hmem : ∀ x : ℂ, x ^ (p - 1) = 1 → x ∈ K)
    (hσ : ∀ (x : ℂ) (hx : x ^ (p - 1) = 1), σ ⟨x, hmem x hx⟩ = x ^ u) (hu : u ≠ 0)
    (cs : Fin 5 → MulChar (ZMod p) ℂ) (n : ℕ) :
    ∃ h : kummerSum cs n ∈ K, σ ⟨kummerSum cs n, h⟩ = kummerSum (cs ^ u) n := by
  classical
  set t : GaloisField p n × GaloisField p n → ℂ :=
    fun x => ∏ i, liftChar (cs i) n (unitFactor x i) with ht
  have hZ : ∀ x : ℂ, (x = 0 ∨ x ^ (p - 1) = 1) → ∃ h : x ∈ K, σ ⟨x, h⟩ = x ^ u := by
    rintro x (rfl | hx)
    · refine ⟨zero_mem K, ?_⟩
      rw [zero_pow hu]
      exact map_zero σ
    · exact ⟨hmem x hx, hσ x hx⟩
  have hZt : ∀ x, t x = 0 ∨ t x ^ (p - 1) = 1 := by
    intro x
    by_cases h : ∃ i, liftChar (cs i) n (unitFactor x i) = 0
    · obtain ⟨i, hi⟩ := h
      left; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    · right
      push Not at h
      rw [ht]
      simp only [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro i _
      rcases liftChar_zero_or (cs i) n (unitFactor x i) with h0 | h1
      · exact absurd h0 (h i)
      · exact h1
  choose hK hσt using fun x => hZ (t x) (hZt x)
  let tK : GaloisField p n × GaloisField p n → K := fun x => ⟨t x, hK x⟩
  have hsum : kummerSum cs n = K.subtype (∑ x, tK x) := by
    simp [kummerSum, tK, ht, map_sum]
  refine ⟨hsum ▸ (∑ x, tK x).2, ?_⟩
  have : (⟨kummerSum cs n, hsum ▸ (∑ x, tK x).2⟩ : K) = ∑ x, tK x := Subtype.ext hsum
  rw [this, map_sum]
  simp only [kummerSum, Pi.pow_apply, liftChar_pow, MulChar.pow_apply' _ hu, Finset.prod_pow]
  exact Finset.sum_congr rfl fun x _ => hσt x

/-- **Galois invariance** (Step B; Euler/GaloisInvariance.lean):
`kummerSum (cs ^ u) n = σ_u (kummerSum cs n)` for the automorphism `σ_u : ζ ↦ ζ^u` of `ℚ(μ_{p-1})`
(any `u` coprime to `orderOf cs` is congruent mod `orderOf cs` to a `u'` coprime to `p - 1`), so the
total multiplicity (integer coefficients, algebraic bases by `IsAlgExpPolyMult.of_intRep`) is
preserved. -/
theorem hasTotalMult_pow_of_coprime (cs : Fin 5 → MulChar (ZMod p) ℂ) (u : ℕ)
    (hu : Nat.Coprime u (orderOf cs)) {v : ℂ} (h : HasTotalMult (kummerSum cs) v) :
    HasTotalMult (kummerSum (cs ^ u)) v := by
  classical
  have : NeZero (p - 1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hMN : orderOf cs ∣ p - 1 := orderOf_dvd_of_pow_eq_one (tuple_pow_card_sub_one cs)
  obtain ⟨u', hu0, hu', hmod⟩ := exists_coprime_lift _ _ u hMN hu
  have hcs : cs ^ u = cs ^ u' := pow_eq_pow_iff_modEq.2 hmod.symm
  obtain ⟨K, hK, hmem, σ, hσ⟩ := exists_subfield_pow_hom (p - 1) u' hu'
  have hS := fun n => kummerSum_pow_eq_hom K σ u' hmem hσ hu0 cs n
  choose hSK hSσ using hS
  obtain ⟨κ, _, c, a, ha, hrep, rfl⟩ := h
  have h1 := IsAlgExpPolyMult.of_intRep K hK hSK c a ha hrep
  have h2 := IsAlgExpPolyMult.map_hom (T := kummerSum (cs ^ u)) K hK σ hSK
    (fun n => by rw [hcs]; exact (hSσ n).symm) h1
  obtain ⟨d, m, α, h0, -, hrep', hsum⟩ := h2
  refine ⟨Fin d, inferInstance, m, α, h0, hrep', ?_⟩
  exact_mod_cast hsum

/-- Finite sums of exponential polynomials. -/
theorem HasTotalMult.add {S S' : ℕ → ℂ} {v v' : ℂ} (h : HasTotalMult S v)
    (h' : HasTotalMult S' v') :
    HasTotalMult (fun n => S n + S' n) (v + v') := by
  obtain ⟨κ, _, c, a, ha, hS, rfl⟩ := h
  obtain ⟨κ', _, c', a', ha', hS', rfl⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim a a', ?_, fun n hn => ?_, ?_⟩
  · rintro (x | x)
    exacts [ha x, ha' x]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hS n hn, hS' n hn]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem hasTotalMult_sum {ι : Type*} (s : Finset ι) (S : ι → ℕ → ℂ) (v : ι → ℂ)
    (h : ∀ i ∈ s, HasTotalMult (S i) (v i)) :
    HasTotalMult (fun n => ∑ i ∈ s, S i n) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, fun x => x.elim0, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Every character of a finite field is a power of a generator `ε`. -/
theorem exists_pow_eq_of_orderOf (K : Type*) [Field K] [Fintype K] (ε : MulChar K ℂ)
    (hε : orderOf ε = Fintype.card K - 1) (l : MulChar K ℂ) : ∃ j : ℕ, ε ^ j = l := by
  classical
  have hcard : Nat.card (MulChar K ℂ) = Fintype.card K - 1 := by
    rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ, Nat.card_eq_fintype_card,
      Fintype.card_units]
  have htop : Subgroup.zpowers ε = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hε, hcard]
  have : l ∈ Subgroup.zpowers ε := htop ▸ Subgroup.mem_top l
  rw [← mem_powers_iff_mem_zpowers] at this
  exact this

/-- A tuple of characters is `(ε^{(p-1)/D · bᵢ})ᵢ` for `D = orderOf cs`. -/
theorem exists_exponents (cs : Fin 5 → MulChar (ZMod p) ℂ) (ε : MulChar (ZMod p) ℂ)
    (hε : orderOf ε = p - 1) :
    orderOf cs ∣ p - 1 ∧ ∃ b : Fin 5 → ℕ, cs = fun i => ε ^ ((p - 1) / orderOf cs * b i) := by
  have hε' : orderOf ε = Fintype.card (ZMod p) - 1 := by simpa using hε
  choose j hj using fun i => exists_pow_eq_of_orderOf (ZMod p) ε hε' (cs i)
  have hεp : ε ^ (p - 1) = 1 := hε ▸ pow_orderOf_eq_one ε
  have h1 : cs ^ (p - 1) = 1 := by
    funext i
    rw [Pi.pow_apply, ← hj i, ← pow_mul, mul_comm, pow_mul, hεp, one_pow]
    rfl
  have hdvd : orderOf cs ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  refine ⟨hdvd, ?_⟩
  obtain ⟨m', hm'⟩ := hdvd
  set D := orderOf cs with hD
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hm'
      have : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      omega
    · exact h0
  have hdiv : (p - 1) / D = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hDpos
  have h2 : ∀ i, m' ∣ j i := by
    intro i
    have h3 : cs ^ D = 1 := pow_orderOf_eq_one cs
    have h4 : (cs i) ^ D = 1 := by simpa using congrFun h3 i
    rw [← hj i, ← pow_mul] at h4
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hε, hm', mul_comm (j i) D] at this
    exact Nat.dvd_of_mul_dvd_mul_left hDpos this
  choose b hb using h2
  refine ⟨b, funext fun i => ?_⟩
  rw [hdiv, ← hb i, hj i]

/-- **Cover relation** (Steps A + C; Euler/KummerCount, KummerCover, CoverMultiplicativity,
ChiPointCount): `Y = {t^D = U_b} → W = {s^c = U_b}` is a `μ_{q^β}`-cover of the
arrangement-complement covers, with point counts `N_n(Y) = Σ_{k<D} kummerSum (cs^k) n`,
`N_n(W) = Σ_{k<c} kummerSum (cs^(q^β k)) n`, and `χ(Y) = q^β χ(W)`. -/
theorem cover_relation (_hp : p ≠ 2) (E : (Fin 5 → MulChar (ZMod p) ℂ) → ℂ)
    (hE : ∀ cs, HasTotalMult (kummerSum cs) (E cs)) (cs : Fin 5 → MulChar (ZMod p) ℂ)
    (hD : 1 < orderOf cs) (q : ℕ) (hq : q.Prime) (hqD : q ∣ orderOf cs) (β c : ℕ)
    (hDc : orderOf cs = q ^ β * c) (_hqc : ¬ q ∣ c) :
    ∑ k ∈ range (orderOf cs), E (cs ^ k) = (q ^ β : ℂ) * ∑ k ∈ range c, E ((cs ^ (q ^ β)) ^ k) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨ε, hε⟩ := exists_mulChar_orderOf (ZMod p)
  rw [ZMod.card] at hε
  obtain ⟨hDdvd, b, hb⟩ := exists_exponents cs ε hε
  have hDpos : 0 < orderOf cs := by omega
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hDc; omega
    · exact h0
  have : NeZero c := ⟨hcpos.ne'⟩
  have : NeZero (q ^ β * c) := ⟨by rw [← hDc]; exact hDpos.ne'⟩
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨m', hm'⟩ := hDdvd
  have hdiv : (p - 1) / orderOf cs = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hDpos
  rw [hdiv] at hb
  have hqp : q ≠ p := by
    intro h
    have : q ∣ p - 1 := hqD.trans ⟨m', hm'⟩
    rw [h] at this
    have := Nat.le_of_dvd hp1 this
    omega
  have hDk : q ^ β * c ∣ p - 1 := ⟨m', by rw [← hDc]; exact hm'⟩
  have hbq : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ q ^ β * c → ¬ ∀ i, ℓ' ∣ b i := by
    intro ℓ' hℓ' hd hall
    rw [← hDc] at hd
    obtain ⟨t, ht⟩ := hd
    have hpow : cs ^ t = 1 := by
      funext i
      obtain ⟨u, hu⟩ := hall i
      have : cs i = ε ^ (m' * b i) := congrFun hb i
      simp only [Pi.pow_apply, Pi.one_apply, this, ← pow_mul]
      have h5 : m' * b i * t = (p - 1) * u := by
        rw [hu, hm', ht]; ring
      rw [h5, pow_mul, ← hε, pow_orderOf_eq_one, one_pow]
    have h6 := orderOf_dvd_of_pow_eq_one hpow
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, mul_zero] at ht; omega
      · exact h0
    have := Nat.le_of_dvd htpos h6
    have h7 : orderOf cs = ℓ' * t := ht
    have : 2 ≤ ℓ' := hℓ'.two_le
    nlinarith
  obtain ⟨χY, χW, hrel, hY, hW⟩ := exists_chi_cover p q hqp β c hDk b hbq
  -- the sums over `Y` and `W`
  have hbY : ∀ n : ℕ, 1 ≤ n → (kummerCount p n (q ^ β * c) b : ℂ) =
      ∑ k ∈ range (orderOf cs), kummerSum (cs ^ k) n := by
    intro n hn
    rw [kummerCount_eq_sum (Nat.one_le_iff_ne_zero.1 hn) (D := q ^ β * c)
      (by simpa using hDk) ε hε b]
    have h' : (fun i => ε ^ ((p - 1) / (q ^ β * c) * b i)) = cs := by
      rw [← hDc, hdiv]; exact hb.symm
    rw [h', hDc]
  have hbW : ∀ n : ℕ, 1 ≤ n → (kummerCount p n c b : ℂ) =
      ∑ k ∈ range c, kummerSum ((cs ^ (q ^ β)) ^ k) n := by
    intro n hn
    rw [kummerCount_eq_sum (Nat.one_le_iff_ne_zero.1 hn) (D := c)
      ((Dvd.intro_left _ rfl).trans hDk) ε hε b]
    have hc' : (p - 1) / c = q ^ β * m' := by
      apply Nat.div_eq_of_eq_mul_left hcpos
      rw [hm', hDc]; ring
    have h' : (fun i => ε ^ ((p - 1) / c * b i)) = cs ^ (q ^ β) := by
      funext i
      rw [Pi.pow_apply, congrFun hb i, ← pow_mul, hc']
      congr 1; ring
    rw [h']
  have hYs := hasTotalMult_sum (range (orderOf cs)) (fun k n => kummerSum (cs ^ k) n)
    (fun k => E (cs ^ k)) (fun k _ => hE (cs ^ k))
  have hWs := hasTotalMult_sum (range c) (fun k n => kummerSum ((cs ^ (q ^ β)) ^ k) n)
    (fun k => E ((cs ^ (q ^ β)) ^ k)) (fun k _ => hE ((cs ^ (q ^ β)) ^ k))
  obtain ⟨κ, _, cc, a, ha, hrep, hsum⟩ := hYs
  obtain ⟨κ', _, cc', a', ha', hrep', hsum'⟩ := hWs
  have h1 := hY (fun x => (cc x : ℂ)) a ha (fun n hn => by rw [hbY n hn]; exact hrep n hn)
  have h2 := hW (fun x => (cc' x : ℂ)) a' ha' (fun n hn => by rw [hbW n hn]; exact hrep' n hn)
  rw [← hsum, ← hsum', h1, h2, hrel]
  push_cast
  ring

/-! ### Assembly -/

/-- **Euler characteristic of every Kummer sheaf on `X'` is `2`**, given existence of
exponential-polynomial representations for every tuple. -/
theorem totalMult_kummerSum_eq_two_of_exists (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hex : ∀ cs : Fin 5 → MulChar (ZMod p) ℂ, ∃ (T : Finset ℂ) (m : ℂ → ℂ), (∀ x ∈ T, x ≠ 0) ∧
      (∀ x, ∃ z : ℤ, m x = z) ∧
      ∀ n : ℕ, 1 ≤ n → kummerSum cs n = ∑ x ∈ T, m x * x ^ n)
    (cs : Fin 5 → MulChar (ZMod p) ℂ)
    {κ : Type} [Fintype κ] (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → kummerSum cs n = ∑ k, c k * a k ^ n) :
    ∑ k, c k = 2 := by
  classical
  have hex' : ∀ cs : Fin 5 → MulChar (ZMod p) ℂ, ∃ v, HasTotalMult (kummerSum cs) v := fun cs => by
    obtain ⟨T, m, hT, hz, hm⟩ := hex cs
    exact ⟨_, hasTotalMult_of_rep T m hT hz hm⟩
  choose E hE using hex'
  have hord : ∀ g : Additive (Fin 5 → MulChar (ZMod p) ℂ), addOrderOf g = orderOf g.toMul :=
    fun g => addOrderOf_ofMul_eq_orderOf g.toMul
  let e : Additive (Fin 5 → MulChar (ZMod p) ℂ) → ℂ := fun g => E g.toMul
  have key : ∀ g, e g = 2 := by
    refine euler_eq_two_of_galois_cover e ?_ ?_ ?_
    · exact hasTotalMult_unique (hE 1) hasTotalMult_kummerSum_one
    · intro g u hu
      rw [hord] at hu
      exact hasTotalMult_unique (hE _) (hasTotalMult_pow_of_coprime g.toMul u hu (hE g.toMul))
    · intro g hg q hq hqD β c hDc hqc
      simp only [hord] at hg hqD hDc ⊢
      have := cover_relation hp E hE g.toMul hg q hq hqD β c hDc hqc
      simpa [e, toMul_nsmul] using this
  exact (hE cs).sum_eq c a ha h |>.symm ▸ key (Additive.ofMul cs)

end DirichletWeylBound.CharSum.Assembly
