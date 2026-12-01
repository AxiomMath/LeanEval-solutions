module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs

@[expose] public section

namespace RandomGeneration.ClassS

open TauCeti

/-- A natural-number code of a Lie type index: (constructor tag, rank/`m` parameter, prime,
exponent). -/
def lieCode : LieTypeIndex → ℕ × ℕ × ℕ × ℕ
  | .A n q => (0, n, q.p, q.exponent)
  | .twistedA n q => (1, n, q.p, q.exponent)
  | .B n q => (2, n, q.p, q.exponent)
  | .C n q => (3, n, q.p, q.exponent)
  | .D n q => (4, n, q.p, q.exponent)
  | .twistedD n q => (5, n, q.p, q.exponent)
  | .E6 q => (6, 0, q.p, q.exponent)
  | .E7 q => (7, 0, q.p, q.exponent)
  | .E8 q => (8, 0, q.p, q.exponent)
  | .F4 q => (9, 0, q.p, q.exponent)
  | .G2 q => (10, 0, q.p, q.exponent)
  | .twistedE6 q => (11, 0, q.p, q.exponent)
  | .trialityD4 q => (12, 0, q.p, q.exponent)
  | .suzuki m => (13, m, 0, 0)
  | .reeG2 m => (14, m, 0, 0)
  | .reeF4 m => (15, m, 0, 0)
  | .tits => (16, 0, 0, 0)

theorem lieCode_injective : Function.Injective lieCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [lieCode, PrimePower.ext_iff]

theorem primePower_p_le_card (q : PrimePower) : q.p ≤ q.p ^ q.exponent := by
  have := q.prime_p.pos
  exact Nat.le_self_pow q.exponent_pos.ne' _

theorem primePower_exponent_le_card (q : PrimePower) : q.exponent ≤ q.p ^ q.exponent := by
  have h := Nat.lt_pow_self (a := q.p) (n := q.exponent) q.prime_p.one_lt
  exact h.le

theorem lieCode_mem_box (d : ValidLieTypeIndex) (N : ℕ) (hr : d.rank ≤ N)
    (hq : d.fieldOrder ≤ N) :
    lieCode d.1 ∈ Finset.range 17 ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1) := by
  obtain ⟨d, hd⟩ := d
  simp only [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType, ValidLieTypeIndex.fieldOrder] at hr hq
  have h2 : ∀ m : ℕ, 2 ^ (2 * m + 1) ≤ N → m < N + 1 := by
    intro m hm
    have := Nat.lt_two_pow_self (n := m)
    have : 2 ^ m ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : ∀ m : ℕ, 3 ^ (2 * m + 1) ≤ N → m < N + 1 := by
    intro m hm
    have := Nat.lt_pow_self (a := 3) (n := m) (by norm_num)
    have : 3 ^ m ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : ∀ q : PrimePower, q.p ≤ q.p ^ q.exponent := primePower_p_le_card
  have he : ∀ q : PrimePower, q.exponent ≤ q.p ^ q.exponent := primePower_exponent_le_card
  cases d <;> simp [lieCode] at hr hq ⊢ <;>
    first
    | (have := hp ‹PrimePower›; have := he ‹PrimePower›; omega)
    | (have := h2 _ hq; omega)
    | (have := h3 _ hq; omega)
    | skip
  all_goals done

/-- The valid Lie type indices of rank and field order at most `N` form a finite set of size at
most `17 (N+1)^3`. -/
theorem exists_finset_validLie (N : ℕ) :
    ∃ D : Finset ValidLieTypeIndex,
      (∀ d : ValidLieTypeIndex, d.rank ≤ N → d.fieldOrder ≤ N → d ∈ D) ∧
      D.card ≤ 17 * (N + 1) ^ 3 := by
  classical
  let S : Set ValidLieTypeIndex := {d | d.rank ≤ N ∧ d.fieldOrder ≤ N}
  let box : Finset (ℕ × ℕ × ℕ × ℕ) := Finset.range 17 ×ˢ Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hinj : Set.InjOn (fun d : ValidLieTypeIndex => lieCode d.1) S := fun a _ b _ h =>
    Subtype.ext (lieCode_injective h)
  have hmaps : Set.MapsTo (fun d : ValidLieTypeIndex => lieCode d.1) S (box : Set _) :=
    fun d hd => lieCode_mem_box d N hd.1 hd.2
  have hfin : S.Finite := Set.Finite.of_injOn hmaps hinj box.finite_toSet
  refine ⟨hfin.toFinset, fun d h1 h2 => by simpa [S] using And.intro h1 h2, ?_⟩
  calc hfin.toFinset.card ≤ box.card :=
        Finset.card_le_card_of_injOn (fun d : ValidLieTypeIndex => lieCode d.1)
          (fun d hd => by simpa using hmaps (by simpa [S] using hd)) (by
            intro a ha b hb h
            exact hinj (by simpa [S] using ha) (by simpa [S] using hb) h)
    _ = 17 * (N + 1) ^ 3 := by simp [box]; ring

theorem one_le_rank (d : ValidLieTypeIndex) : 1 ≤ d.rank := by
  obtain ⟨d, hd⟩ := d
  have h := ((LieTypeIndex.valid_iff _).mp hd).1
  cases d <;> simp_all [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType] <;> omega

/-! ### Class numbers of central extensions -/

/-- The number of conjugacy classes of a finite group is at most `|Z| · k(G/Z)`. -/
theorem natCard_conjClasses_le_center_mul (G : Type*) [Group G] [Finite G] :
    Nat.card (ConjClasses G) ≤
      Nat.card (Subgroup.center G) * Nat.card (ConjClasses (G ⧸ Subgroup.center G)) := by
  classical
  have hrep : ∀ c : ConjClasses (G ⧸ Subgroup.center G), ∃ g : G,
      ConjClasses.mk (g : G ⧸ Subgroup.center G) = c := fun c => by
    obtain ⟨q, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, rfl⟩
  choose rep hrep using hrep
  let F : ConjClasses (G ⧸ Subgroup.center G) × Subgroup.center G → ConjClasses G :=
    fun x => ConjClasses.mk (rep x.1 * (x.2 : G))
  have hF : Function.Surjective F := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    have h1 := hrep (ConjClasses.mk (g : G ⧸ Subgroup.center G))
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h1
    obtain ⟨x, hx⟩ := h1
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    have h2 : ((h * rep (ConjClasses.mk (g : G ⧸ Subgroup.center G)) * h⁻¹ : G) :
        G ⧸ Subgroup.center G) = g := by simpa using hx
    have h3 : (h * rep (ConjClasses.mk (g : G ⧸ Subgroup.center G)) * h⁻¹)⁻¹ * g ∈
        Subgroup.center G := by
      rw [← QuotientGroup.eq]; exact h2
    refine ⟨(ConjClasses.mk (g : G ⧸ Subgroup.center G), ⟨_, h3⟩), ?_⟩
    simp only [F]
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨h, ?_⟩
    have hz := Subgroup.mem_center_iff.1 h3
    set r := rep (ConjClasses.mk (g : G ⧸ Subgroup.center G))
    set z := (h * r * h⁻¹)⁻¹ * g with hzdef
    have e1 : h * (r * z) * h⁻¹ = (h * r * h⁻¹) * (h * z * h⁻¹) := by group
    have e2 : h * z * h⁻¹ = z := by rw [hz h]; group
    rw [e1, e2, hzdef]; group
  have := Nat.card_le_card_of_surjective F hF
  rw [Nat.card_prod] at this
  linarith [mul_comm (Nat.card (ConjClasses (G ⧸ Subgroup.center G))) (Nat.card (Subgroup.center G))]

/-- Isomorphic finite groups have the same number of conjugacy classes (one inequality suffices
here). -/
theorem natCard_conjClasses_le_of_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G]
    (e : H ≃* G) : Nat.card (ConjClasses H) ≤ Nat.card (ConjClasses G) := by
  have : Finite H := Finite.of_equiv G e.symm.toEquiv
  have hsurj : Function.Surjective (ConjClasses.map (e.symm : G →* H)) :=
    ConjClasses.map_surjective e.symm.surjective
  exact Nat.card_le_card_of_surjective _ hsurj

/-- The centre of an absolutely irreducible subgroup of `SL_n(K)` has order at most `n`. -/
theorem natCard_center_le {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (T : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) (hT : AschLinS.AbsIrrSL T) :
    Nat.card (Subgroup.center T) ≤ n := by
  classical
  have hscalar : ∀ z : Subgroup.center T, ∃ r : K,
      (z.1.1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) r := by
    intro z
    have hz : ∀ t : T, (t.1 : Matrix (Fin n) (Fin n) K) * z.1.1 = z.1.1 * t.1 := fun t => by
      have := Subgroup.mem_center_iff.1 z.2 t
      have := congrArg (fun x : T => ((x.1 : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K)) this
      simpa using this
    have hall : ∀ X : Matrix (Fin n) (Fin n) K, X * z.1.1 = z.1.1 * X := by
      intro X
      have hX : X ∈ Subalgebra.centralizer K {(z.1.1 : Matrix (Fin n) (Fin n) K)} := by
        have htop : X ∈ (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)) := Submodule.mem_top
        rw [← hT] at htop
        have hle : Submodule.span K (((↑) : Matrix.SpecialLinearGroup (Fin n) K →
            Matrix (Fin n) (Fin n) K) '' (T : Set (Matrix.SpecialLinearGroup (Fin n) K))) ≤
            (Subalgebra.centralizer K {(z.1.1 : Matrix (Fin n) (Fin n) K)}).toSubmodule := by
          rw [Submodule.span_le]
          rintro _ ⟨t, ht, rfl⟩
          rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact (hz ⟨t, ht⟩).symm
        exact hle htop
      rw [Subalgebra.mem_centralizer_iff] at hX
      exact (hX _ rfl).symm
    have := Matrix.mem_range_scalar_of_commute_single
      (M := (z.1.1 : Matrix (Fin n) (Fin n) K)) (fun i j _ => hall _)
    exact this.imp fun r hr => hr.symm
  choose r hr using hscalar
  have hpow : ∀ z, r z ^ n = 1 := by
    intro z
    have h1 := Matrix.SpecialLinearGroup.det_coe (z.1.1)
    rw [hr z] at h1
    simpa [Matrix.scalar_apply, Matrix.det_diagonal] using h1
  let f : Subgroup.center T → ((Polynomial.nthRoots n (1 : K)).toFinset) :=
    fun z => ⟨r z, by simpa [Polynomial.mem_nthRoots hn] using hpow z⟩
  have hf : Function.Injective f := by
    intro a b hab
    have : r a = r b := congrArg Subtype.val hab
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    rw [hr a, hr b, this]
  calc Nat.card (Subgroup.center T) ≤ Nat.card ((Polynomial.nthRoots n (1 : K)).toFinset) :=
        Nat.card_le_card_of_injective f hf
    _ = (Polynomial.nthRoots n (1 : K)).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (Polynomial.nthRoots n (1 : K)).card := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

theorem quasi_of_slQuasi {K : Type*} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)} (h : AschLinS.IsQuasisimpleSL T) :
    IsQuasisimpleGrp ↥T := by
  refine ⟨?_, h.2⟩
  apply Subgroup.map_injective (Subgroup.subtype_injective T)
  have h1 := Subgroup.map_commutator (⊤ : Subgroup ↥T) ⊤ T.subtype
  rw [Subgroup.map_top, Subgroup.range_subtype] at h1
  rw [Subgroup.map_top, Subgroup.range_subtype]
  exact (show commutator ↥T = ⁅(⊤ : Subgroup ↥T), ⊤⁆ from rfl) ▸ h1.trans h.1

/-! ### Arithmetic: polynomial in `n` is absorbed by `qpoly` -/

/-- A power of `n` is bounded by `qpoly`. -/
theorem rpow_le_qpoly {n : ℕ} (hn : 2 ≤ n) {k Q : ℝ} (hk : 0 ≤ k) (hQ : 1 ≤ Q) :
    (n : ℝ) ^ k ≤ qpoly k n Q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ Real.logb 2 Q := Real.logb_nonneg one_lt_two hQ
  have hb2 : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
  have h1 : (n : ℝ) ^ k ≤ Real.exp (k * Real.sqrt ((n : ℝ) + 1)) := by
    calc (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ k :=
          Real.rpow_le_rpow (by positivity) (by linarith) hk
      _ = Real.exp (k * Real.log ((n : ℝ) + 1)) := by
          rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (log_le_sqrt (by linarith)) hk)
  have h2 : (1 : ℝ) ≤ (Real.logb 2 Q + 1) ^ (k * Real.logb 2 ((n : ℝ) + 1) + k) :=
    Real.one_le_rpow (by linarith) (by positivity)
  unfold qpoly
  calc (n : ℝ) ^ k ≤ Real.exp (k * Real.sqrt ((n : ℝ) + 1)) * 1 := by rw [mul_one]; exact h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- Arithmetic of the final count (trivial class number bound `k ≤ |S| ≤ B^{c₀ (log₂ B + 3)}`). -/
theorem cross_arith {c1 C6 c0 : ℝ} (hc1 : 0 < c1) (hc1' : c1 ≤ 1) (hc0 : 0 ≤ c0)
    (hC6 : 0 ≤ C6) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ (n N : ℕ) (Q : ℝ), 3 ≤ n → 1 ≤ Q →
      (N : ℝ) ≤ ((n : ℝ) / c1) ^ 4 + 1 →
      17 * ((N : ℝ) + 1) ^ 3 * (C6 * ((N : ℝ) + 1)) *
        ((n : ℝ) * (((n : ℝ) / c1) ^ 4) ^ (c0 * (Real.logb 2 (((n : ℝ) / c1) ^ 4) + 3)))
        ≤ C * qpoly c n Q := by
  set a : ℝ := (1 / c1) ^ 4 with ha
  have ha1 : 1 ≤ a := one_le_pow₀ (by rw [le_div_iff₀ hc1]; linarith)
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := Real.log a + 4 with hK
  set M : ℝ := 1 / Real.log 2 + 3 with hM
  have hK4 : 4 ≤ K := by linarith
  have hM0 : 0 < M := by positivity
  refine ⟨17 * 81 * C6 * a ^ (4 : ℕ), 16 * (17 + c0 * M * K ^ 2), by positivity, by positivity,
    fun n N Q hn hQ hN => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : ((n : ℝ) / c1) ^ 4 = a * (n : ℝ) ^ 4 := by
    rw [ha, div_pow, one_div, inv_pow, div_eq_inv_mul]
  rw [hB] at hN ⊢
  have hnB : (n : ℝ) ^ 4 ≥ 1 := one_le_pow₀ (by linarith)
  have hBge : 1 ≤ a * (n : ℝ) ^ 4 := by nlinarith
  have hN1 : (N : ℝ) + 1 ≤ 3 * (a * (n : ℝ) ^ 4) := by linarith
  have hNnn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  set L1 : ℝ := Real.log ((n : ℝ) + 1) with hL1
  have hL : 1 ≤ L1 := by
    rw [hL1, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  -- log B
  have hlogB : Real.log (a * (n : ℝ) ^ 4) = Real.log a + 4 * Real.log n := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; norm_num
  have hlogn : Real.log n ≤ L1 := Real.log_le_log hn0 (by linarith)
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogB0 : 0 ≤ Real.log (a * (n : ℝ) ^ 4) := Real.log_nonneg hBge
  have hlogBK : Real.log (a * (n : ℝ) ^ 4) ≤ K * L1 := by
    rw [hlogB, hK]; nlinarith
  have hKL : 1 ≤ K * L1 := by nlinarith
  have hlb : Real.logb 2 (a * (n : ℝ) ^ 4) + 3 ≤ M * K * L1 := by
    have : Real.logb 2 (a * (n : ℝ) ^ 4) ≤ K * L1 * (1 / Real.log 2) := by
      rw [Real.logb, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hlogBK (by positivity)
    rw [hM]; nlinarith
  have hlb0 : 0 ≤ Real.logb 2 (a * (n : ℝ) ^ 4) + 3 := by
    have := Real.logb_nonneg one_lt_two hBge; linarith
  have hexp : (a * (n : ℝ) ^ 4) ^ (c0 * (Real.logb 2 (a * (n : ℝ) ^ 4) + 3)) ≤
      Real.exp (c0 * M * K ^ 2 * L1 ^ 2) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    have h1 : c0 * (Real.logb 2 (a * (n : ℝ) ^ 4) + 3) ≤ c0 * (M * K * L1) :=
      mul_le_mul_of_nonneg_left hlb hc0
    calc Real.log (a * (n : ℝ) ^ 4) * (c0 * (Real.logb 2 (a * (n : ℝ) ^ 4) + 3))
        ≤ (K * L1) * (c0 * (M * K * L1)) :=
          mul_le_mul hlogBK h1 (mul_nonneg hc0 hlb0) (by positivity)
      _ = _ := by ring
  have hn17 : (n : ℝ) ^ (17 : ℕ) ≤ Real.exp (17 * L1 ^ 2) := by
    calc (n : ℝ) ^ (17 : ℕ) ≤ ((n : ℝ) + 1) ^ (17 : ℕ) :=
          pow_le_pow_left₀ hn0.le (by linarith) _
      _ = Real.exp (17 * L1) := by
          rw [hL1, ← Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) + 1), ← Real.exp_nat_mul]
          simp
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hq : Real.exp ((17 + c0 * M * K ^ 2) * L1 ^ 2) ≤
      qpoly (16 * (17 + c0 * M * K ^ 2)) n Q := by
    have hb : 0 ≤ Real.logb 2 Q := Real.logb_nonneg one_lt_two hQ
    have hb2 : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hcc : 0 ≤ 16 * (17 + c0 * M * K ^ 2) := by positivity
    have h2 : (1 : ℝ) ≤ (Real.logb 2 Q + 1) ^
        (16 * (17 + c0 * M * K ^ 2) * Real.logb 2 ((n : ℝ) + 1) +
          16 * (17 + c0 * M * K ^ 2)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h3 := exp_mul_log_sq_le (a := 17 + c0 * M * K ^ 2) (x := (n : ℝ) + 1) (by positivity)
      (by linarith)
    unfold qpoly
    calc _ ≤ Real.exp ((16 * (17 + c0 * M * K ^ 2)) * Real.sqrt ((n : ℝ) + 1)) * 1 := by
          rw [mul_one]; exact h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hexp0 := (Real.exp_pos (c0 * M * K ^ 2 * L1 ^ 2)).le
  have hn170 : 0 ≤ (n : ℝ) ^ (17 : ℕ) := by positivity
  have hapow : 0 ≤ a ^ (4 : ℕ) := by positivity
  calc 17 * ((N : ℝ) + 1) ^ 3 * (C6 * ((N : ℝ) + 1)) *
        ((n : ℝ) * (a * (n : ℝ) ^ 4) ^ (c0 * (Real.logb 2 (a * (n : ℝ) ^ 4) + 3)))
      ≤ 17 * ((N : ℝ) + 1) ^ 3 * (C6 * ((N : ℝ) + 1)) *
        ((n : ℝ) * Real.exp (c0 * M * K ^ 2 * L1 ^ 2)) := by gcongr
    _ = 17 * C6 * (((N : ℝ) + 1) ^ 4 * (n : ℝ)) * Real.exp (c0 * M * K ^ 2 * L1 ^ 2) := by ring
    _ ≤ 17 * C6 * ((3 * (a * (n : ℝ) ^ 4)) ^ 4 * (n : ℝ)) * Real.exp (c0 * M * K ^ 2 * L1 ^ 2) := by
        gcongr
    _ = (17 * 81 * C6 * a ^ (4 : ℕ)) * (n : ℝ) ^ (17 : ℕ) * Real.exp (c0 * M * K ^ 2 * L1 ^ 2) := by
        ring
    _ ≤ (17 * 81 * C6 * a ^ (4 : ℕ)) * Real.exp (17 * L1 ^ 2) * Real.exp (c0 * M * K ^ 2 * L1 ^ 2) := by
        gcongr
    _ = (17 * 81 * C6 * a ^ (4 : ℕ)) * Real.exp ((17 + c0 * M * K ^ 2) * L1 ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr

end RandomGeneration.ClassS
