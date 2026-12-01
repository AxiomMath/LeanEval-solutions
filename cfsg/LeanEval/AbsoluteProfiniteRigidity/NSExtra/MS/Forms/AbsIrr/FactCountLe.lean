module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-!
# Absolutely irreducible subgroups, case B: counting factorisations

Node 12 of `BLUEPRINT-AbsIrr.md` (§2 step B4 arithmetic; split from `CaseB.lean`).

Main result `factCount_le`: if the class counts satisfy `B m ≤ C · qpoly c m q` for `m ≥ 2`, then the
weighted number `factCount B N` of ordered factorisations `N = m₁ ⋯ m_k` (`mᵢ ≥ 2`) is at most
`q^{c' N}` for a constant `c'` depending only on `C, c`.  Helper lemmas: `factCountLe_geom`
(geometric sum), `factCountLe_aux` (an inductive bound on the sum over factorisations),
`factCountLe_nat_bound` (converting the real `qpoly` bound into `B m ≤ A q^m`).

This is elementary arithmetic in the spirit of the counting in Nikolov-Segal, Ann. of Math. 165
(2007) (arXiv 1102.3037) and the quasi-polynomial bounds `QuasiPoly` (`ClassicalForms/ClassS/QuasiPoly.lean`,
originating from the random generation development).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- Geometric sum bound: `1 + 2 + ... + 2^(n-1) ≤ 2^n`. -/
theorem factCountLe_geom (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Inductive bound on the weighted number of ordered factorisations: if `B m ≤ A q^m` for `m ≥ 2`,
then for any finite set `L` of factorisations of `N ≥ 1` into factors `≥ 2`,
`∑ l ∈ L, ∏ B(l i) ≤ (2 A q²)^(N-1)`. -/
theorem factCountLe_aux (A q : ℕ) (hA : 1 ≤ A) (hq : 1 ≤ q) (B : ℕ → ℕ)
    (hB : ∀ m, 2 ≤ m → B m ≤ A * q ^ m) :
    ∀ N : ℕ, 1 ≤ N → ∀ L : Finset (List ℕ),
      (∀ l ∈ L, l.prod = N ∧ ∀ x ∈ l, 2 ≤ x) →
      ∑ l ∈ L, (l.map B).prod ≤ (2 * (A * q ^ 2)) ^ (N - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN L hL
  have hAq : 1 ≤ A * q ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  by_cases hN1 : N = 1
  · subst hN1
    have hsub : L ⊆ {[]} := by
      intro l hl
      obtain ⟨h1, h2⟩ := hL l hl
      rcases l with _ | ⟨a, t⟩
      · simp
      · exfalso
        have ha := h2 a (by simp)
        simp only [List.prod_cons] at h1
        have := Nat.eq_one_of_mul_eq_one_right h1
        omega
    calc ∑ l ∈ L, (l.map B).prod ≤ ∑ l ∈ ({[]} : Finset (List ℕ)), (l.map B).prod :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := by simp
  have hN2 : 2 ≤ N := by omega
  set D : Finset ℕ := N.divisors.filter (2 ≤ ·) with hD
  have hmaps : ∀ l ∈ L, l.headI ∈ D := by
    intro l hl
    obtain ⟨h1, h2⟩ := hL l hl
    rcases l with _ | ⟨a, t⟩
    · simp at h1; omega
    · have ha := h2 a (by simp)
      simp only [List.prod_cons] at h1
      simp only [hD, Finset.mem_filter, Nat.mem_divisors, List.headI_cons]
      exact ⟨⟨⟨t.prod, h1.symm⟩, by omega⟩, ha⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have key : ∀ d ∈ D, ∑ l ∈ L with l.headI = d, (l.map B).prod ≤
      A * q ^ d * (2 * (A * q ^ 2)) ^ (N / d - 1) := by
    intro d hd
    simp only [hD, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdN, -⟩, hd2⟩ := hd
    obtain ⟨e, he⟩ := hdN
    have hd0 : 0 < d := by omega
    have hNd : N / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
    set F := L.filter (fun l => l.headI = d) with hF
    have hFcons : ∀ l ∈ F, l = d :: l.tail := by
      intro l hl
      rw [hF, Finset.mem_filter] at hl
      obtain ⟨hlL, hh⟩ := hl
      rcases l with _ | ⟨a, t⟩
      · obtain ⟨h1, -⟩ := hL _ hlL; simp at h1; omega
      · simp at hh ⊢; exact hh
    have hFprop : ∀ t ∈ F.image List.tail, t.prod = e ∧ ∀ x ∈ t, 2 ≤ x := by
      intro t ht
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
      have hlL := (Finset.mem_filter.1 hl).1
      obtain ⟨h1, h2⟩ := hL l hlL
      have hc := hFcons l hl
      rw [hc] at h1 h2
      refine ⟨?_, fun x hx => h2 x (by simp [hx])⟩
      simp only [List.prod_cons] at h1
      rw [he] at h1
      exact Nat.eq_of_mul_eq_mul_left hd0 h1
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at he; omega
      · exact h
    have he2 : e < N := by rw [he]; nlinarith
    have hih := ih e he2 he1 (F.image List.tail) hFprop
    calc ∑ l ∈ F, (l.map B).prod
        = ∑ l ∈ F, B d * ((l.tail).map B).prod := by
          apply Finset.sum_congr rfl
          intro l hl
          conv_lhs => rw [hFcons l hl]
          simp
      _ = B d * ∑ l ∈ F, ((l.tail).map B).prod := by rw [Finset.mul_sum]
      _ = B d * ∑ t ∈ F.image List.tail, (t.map B).prod := by
          congr 1
          rw [Finset.sum_image]
          intro l hl l' hl' h
          rw [hFcons l hl, hFcons l' hl', h]
      _ ≤ A * q ^ d * (2 * (A * q ^ 2)) ^ (N / d - 1) := by
          rw [hNd]
          exact Nat.mul_le_mul (hB d hd2) hih
  refine (Finset.sum_le_sum key).trans ?_
  -- bound each term by `2 ^ (N/d - 1) * (A q²)^(N-1)`
  have term : ∀ d ∈ D, A * q ^ d * (2 * (A * q ^ 2)) ^ (N / d - 1) ≤
      2 ^ (N / d - 1) * (A * q ^ 2) ^ (N - 1) := by
    intro d hd
    simp only [hD, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdN, -⟩, hd2⟩ := hd
    obtain ⟨e, he⟩ := hdN
    have hd0 : 0 < d := by omega
    have hNd : N / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at he; omega
      · exact h
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [hNd]
    simp only [Nat.add_sub_cancel]
    have h1 : e' + 1 ≤ N - 1 := by
      have h3 : 2 * (e' + 1) ≤ N := he ▸ Nat.mul_le_mul_right _ hd2
      omega
    have h2 : d + 2 * e' ≤ 2 * (N - 1) := by
      have : N = d * (e' + 1) := he
      zify [show 1 ≤ N by omega]
      push_cast [this]
      nlinarith
    calc A * q ^ d * (2 * (A * q ^ 2)) ^ e'
        = 2 ^ e' * (A * A ^ e' * q ^ (d + 2 * e')) := by
          rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ 2 ^ e' * ((A ^ (N - 1)) * q ^ (2 * (N - 1))) := by
          gcongr
          · calc A * A ^ e' = A ^ (e' + 1) := (pow_succ' _ _).symm
              _ ≤ A ^ (N - 1) := Nat.pow_le_pow_right hA h1
      _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.sum_mul, mul_pow 2]
  gcongr
  have hinj : Set.InjOn (fun d => N / d - 1) (D : Set ℕ) := by
    intro d hd d' hd' h
    simp only [hD, Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd hd' h
    obtain ⟨⟨hdN, -⟩, hd2⟩ := hd
    obtain ⟨⟨hdN', -⟩, hd2'⟩ := hd'
    have e1 : N / d * d = N := Nat.div_mul_cancel hdN
    have e2 : N / d' * d' = N := Nat.div_mul_cancel hdN'
    have p1 : 1 ≤ N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdN) (by omega)
    have p2 : 1 ≤ N / d' := Nat.div_pos (Nat.le_of_dvd (by omega) hdN') (by omega)
    have : N / d = N / d' := by omega
    rw [this] at e1
    exact Nat.eq_of_mul_eq_mul_left (by omega) (by linarith : N / d' * d = N / d' * d')
  have himg : D.image (fun d => N / d - 1) ⊆ Finset.range (N - 1) := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
    simp only [hD, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdN, -⟩, hd2⟩ := hd
    have e1 : N / d * d = N := Nat.div_mul_cancel hdN
    have p1 : 1 ≤ N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdN) (by omega)
    simp only [Finset.mem_range]
    have : 2 * (N / d) ≤ N := by nlinarith
    omega
  calc ∑ d ∈ D, 2 ^ (N / d - 1) = ∑ i ∈ D.image (fun d => N / d - 1), 2 ^ i :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (N - 1), 2 ^ i :=
        Finset.sum_le_sum_of_subset himg
    _ ≤ 2 ^ (N - 1) := factCountLe_geom _

/-- Real-to-natural conversion: a real bound `b ≤ C · qpoly c m q` yields a natural bound
`b ≤ A q^m` (for `q ≥ 2`, `m ≥ 2`) with `A` depending only on `C` and `c`. -/
theorem factCountLe_nat_bound (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) : ∃ A : ℕ, 1 ≤ A ∧
    ∀ (q : ℕ), 2 ≤ q → ∀ (b m : ℕ), 2 ≤ m → (b : ℝ) ≤ C * qpoly c m q → b ≤ A * q ^ m := by
  obtain ⟨C0, hC0, h0⟩ := qpoly_sq_le hc
  refine ⟨⌈C * (1 + C0)⌉₊ + 1, by omega, fun q hq b m hm hb => ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hsq := h0 m q hmR hqR
  have hnn : 0 ≤ qpoly c m q := qpoly_nonneg hq1
  have hpow : (q : ℝ) ^ ((m : ℝ) / 4) ≤ (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    linarith
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ hq1
  have hx : qpoly c m q ≤ (1 + C0) * (q : ℝ) ^ m := by
    nlinarith [mul_le_mul_of_nonneg_left hpow hC0.le, sq_nonneg (qpoly c m q - 1)]
  have : (b : ℝ) ≤ ((⌈C * (1 + C0)⌉₊ + 1 : ℕ) : ℝ) * (q : ℝ) ^ m := by
    calc (b : ℝ) ≤ C * qpoly c m q := hb
      _ ≤ C * ((1 + C0) * (q : ℝ) ^ m) := mul_le_mul_of_nonneg_left hx hC
      _ = (C * (1 + C0)) * (q : ℝ) ^ m := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        linarith [Nat.le_ceil (C * (1 + C0))]
  exact_mod_cast this

/-- **Node 12 (arithmetic, N0).**  If `B m ≤ C · qpoly c m q` for `m ≥ 2`, then
`factCount B N ≤ q^{c' N}` with `c'` depending on `C, c` only: the number of ordered
factorisations is `≤ exp(log² N)`, there are `≤ log₂ N` factors, and
`∏ qpoly c mᵢ q ≤ exp(c ∑ √(mᵢ+1)) (log₂ q+1)^{(c log₂ (N+1) + c) log₂ N}` with `∑ mᵢ ≤ N`. -/
theorem factCount_le (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) : ∃ c' : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] (B : ℕ → ℕ),
      (∀ m, 2 ≤ m → (B m : ℝ) ≤ C * qpoly c m (Fintype.card F)) →
      ∀ N : ℕ, 1 ≤ N → factCount B N ≤ Fintype.card F ^ (c' * N) := by
  obtain ⟨A, hA, hAB⟩ := factCountLe_nat_bound C c hC hc
  refine ⟨2 * A + 2, fun F _ _ B hB N hN => ?_⟩
  set q := Fintype.card F with hqdef
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hB' : ∀ m, 2 ≤ m → B m ≤ A * q ^ m := fun m hm => hAB q hq (B m) m hm (hB m hm)
  have hmain : factCount B N ≤ (2 * (A * q ^ 2)) ^ (N - 1) := by
    classical
    unfold factCount
    set s : Set (List ℕ) := {l | l.prod = N ∧ ∀ x ∈ l, 2 ≤ x} with hs
    show ∑ᶠ l ∈ s, (l.map B).prod ≤ _
    rw [finsum_mem_def]
    by_cases hfin : (Function.support (s.indicator fun l => (l.map B).prod)).Finite
    · rw [finsum_eq_sum _ hfin]
      calc ∑ l ∈ hfin.toFinset, s.indicator (fun l => (l.map B).prod) l
          = ∑ l ∈ hfin.toFinset, (l.map B).prod := by
            apply Finset.sum_congr rfl
            intro l hl
            have : l ∈ s := by
              by_contra h
              have := (hfin.mem_toFinset.1 hl)
              exact this (Set.indicator_of_notMem h _)
            exact Set.indicator_of_mem this _
        _ ≤ _ := by
          apply factCountLe_aux A q hA (by omega) B hB' N hN
          intro l hl
          have : l ∈ s := by
            by_contra h
            have := (hfin.mem_toFinset.1 hl)
            exact this (Set.indicator_of_notMem h _)
          exact this
    · rw [finsum_of_infinite_support hfin]; exact Nat.zero_le _
  refine hmain.trans ?_
  have h2A : 2 * A ≤ q ^ (2 * A) :=
    (Nat.lt_two_pow_self (n := 2 * A)).le.trans (Nat.pow_le_pow_left hq _)
  calc (2 * (A * q ^ 2)) ^ (N - 1) = ((2 * A) * q ^ 2) ^ (N - 1) := by ring_nf
    _ ≤ (q ^ (2 * A) * q ^ 2) ^ (N - 1) := by gcongr
    _ = q ^ ((2 * A + 2) * (N - 1)) := by rw [← pow_add, ← pow_mul]
    _ ≤ q ^ ((2 * A + 2) * N) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end NikolovSegal.MS.Forms.AbsIrr
