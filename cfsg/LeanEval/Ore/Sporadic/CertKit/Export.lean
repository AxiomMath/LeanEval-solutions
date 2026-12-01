module

public import LeanEval.Ore.Sporadic.CertKit.Chain

/-!
# CertKit: exporting the class data

`export_of_certs` extracts from the same hypotheses as `ore_of_certs` the per-class statements:
representatives `τ k`, their orders (via the stored power table), exact centraliser orders,
pairwise non-conjugacy, the class cover, and commutator witnesses.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic Finset

/-- Class cover with exact centraliser orders (when `N k ∣ |G|`). -/
theorem class_cover_exact {G : Type*} [Group G] [Fintype G] {m : ℕ} (g : Fin m → G)
    (N : Fin m → ℕ) (hne : ∀ k, g k ≠ 1)
    (hcent : ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set G)) ≤ N k)
    (hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k))
    (hsum : Fintype.card G ≤ 1 + ∑ k, Fintype.card G / N k)
    (hdvd : ∀ k, N k ∣ Fintype.card G) :
    (∀ x : G, x = 1 ∨ ∃ k, IsConj (g k) x) ∧
      ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set G)) = N k := by
  classical
  let S : Fin m → Finset G := fun k => univ.filter fun x => IsConj (g k) x
  have hpos : ∀ k, 0 < Nat.card (Subgroup.centralizer ({g k} : Set G)) := fun k => Nat.card_pos
  have hSc : ∀ k, (S k).card * Nat.card (Subgroup.centralizer ({g k} : Set G)) =
      Fintype.card G := by
    intro k
    have h1 := Subgroup.index_centralizer_eq_ncard (g k)
    have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g k} : Set G))
    have hset : conjugatesOf (g k) = ((S k : Finset G) : Set G) := by
      ext x
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [hset, Set.ncard_coe_finset] at h1
    rw [h1, Nat.card_eq_fintype_card (α := G)] at h2
    rw [← h2, Nat.mul_comm]
  have hS : ∀ k, Fintype.card G / N k ≤ (S k).card := by
    intro k
    calc Fintype.card G / N k ≤
          Fintype.card G / Nat.card (Subgroup.centralizer ({g k} : Set G)) :=
          Nat.div_le_div_left (hcent k) (hpos k)
      _ = (S k).card := by rw [← hSc k, Nat.mul_div_cancel _ (hpos k)]
  have hdisj : ∀ j k, j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxj hxk
    exact hnc j k hjk (hxj.trans hxk.symm)
  have hone : ∀ k, (1 : G) ∉ S k := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hne k (isConj_one_right.1 hk.symm)
  let U : Finset G := insert 1 (univ.biUnion S)
  have hU : U.card = 1 + ∑ k, (S k).card := by
    unfold U
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion]
    · omega
    · intro j _ k _ hjk; exact hdisj j k hjk
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact hone
  have hle : Fintype.card G ≤ U.card := by
    rw [hU]
    refine le_trans hsum ?_
    have := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin m))) => hS k)
    omega
  have hU' : U = univ := Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) hle)
  have hcard : Fintype.card G = 1 + ∑ k, (S k).card := by
    rw [← hU, hU', Finset.card_univ]
  refine ⟨fun x => ?_, fun k => ?_⟩
  · have hx : x ∈ U := by rw [hU']; exact mem_univ x
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, S,
      Finset.mem_filter] at hx
    rcases hx with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk⟩
  · -- equality of the sums forces equality termwise
    have hsumle : ∑ k, Fintype.card G / N k ≤ ∑ k, (S k).card :=
      Finset.sum_le_sum fun k _ => hS k
    have hsumge : ∑ k, (S k).card ≤ ∑ k, Fintype.card G / N k := by omega
    have heq : ∀ k ∈ (univ : Finset (Fin m)), Fintype.card G / N k = (S k).card :=
      (Finset.sum_eq_sum_iff_of_le fun k _ => hS k).1 (le_antisymm hsumle hsumge)
    have hk := heq k (mem_univ k)
    obtain ⟨q, hq⟩ := hdvd k
    have hNpos : 0 < N k := by
      rcases Nat.eq_zero_or_pos (N k) with h0 | h0
      · have := hcent k
        rw [h0] at this
        exact absurd (hpos k) (by omega)
      · exact h0
    have hqeq : Fintype.card G / N k = q := by
      rw [hq]; exact Nat.mul_div_cancel_left _ hNpos
    rw [hqeq] at hk
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · have := hSc k
        rw [← hk, h0] at this
        simp at this
        have := Fintype.card_pos (α := G)
        omega
      · exact h0
    have h2 := hSc k
    rw [← hk, hq] at h2
    -- q * c = N * q
    have : Nat.card (Subgroup.centralizer ({g k} : Set G)) = N k := by
      have h3 : q * Nat.card (Subgroup.centralizer ({g k} : Set G)) = q * N k := by
        rw [h2, Nat.mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hqpos h3
    exact this


variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

/-- **Export of the class data** from the hypotheses of `ore_of_certs` (plus `Nk ∣ order`). -/
theorem export_of_certs (F : GpFacts D Gp A B) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true)
    (hdvd : ∀ k < D.K, D.Nk k ∣ D.order) :
    ∃ τ : Fin D.K → Gp, (∀ k, τ k ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) = D.Nk k) ∧
      (∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) ∧
      (∀ x : Gp, x = 1 ∨ ∃ k, IsConj (τ k) x) ∧
      (∀ k : Fin D.K, ∃ x y : Gp, x * y * x⁻¹ * y⁻¹ = τ k) ∧
      (∀ k : Fin D.K, ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) ((τ k : P D.n) ^ e)) := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  have hex : ∀ k : Fin D.K, ∃ τ ∈ Gp, D.E.PR (D.repC k) τ ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e)) ∧ τ ≠ 1 ∧
      D.ordL.getD k 1 ≤ D.pw ∧ ∃ x ∈ Gp, ∃ y ∈ Gp, τ = x * y * x⁻¹ * y⁻¹ :=
    fun k => rep_spec F.toGenFacts hrep k k.2
  choose τ hτG hτc hτP hτne hτo hτcomm using hex
  have hord : ∀ j k : Fin D.K, D.ordK j k ≤ D.pw := fun j k => max_le (hτo j) (hτo k)
  let g : Fin D.K → Gp := fun k => ⟨τ k, hτG k⟩
  have hcard : Fintype.card Gp = D.order := by
    rw [← Nat.card_eq_fintype_card]; exact F.card
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin D.K, Fintype.card Gp / D.Nk k.val := by
    rw [hcard]
    unfold CertData.sumOK at hsum
    simpa using hsum
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj F hlab hcov hTs hfx j k j.2 k.2 (τ j) (τ k) (hτG j) (hτG k) (hτc j)
        (hτc k) (hτP j) (hτP k) (hord j k) (hpair j k j.2 k.2 h)
    · intro hc
      exact not_conj F hlab hcov hTs hfx k j k.2 j.2 (τ k) (τ j) (hτG k) (hτG j) (hτc k)
        (hτc j) (hτP k) (hτP j) (hord k j) (hpair k j k.2 j.2 h) hc.symm
  have hne : ∀ k, g k ≠ 1 := fun k h => hτne k (congrArg Subtype.val h)
  have hcent : ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set Gp)) ≤ D.Nk k.val := fun k =>
    cent_card F hlab hcov hTs hfx k k.2 (τ k) (hτG k) (hτc k) (hτP k) (hord k k) (hcls k k.2)
  obtain ⟨hcv, hce⟩ := class_cover_exact g (fun k => D.Nk k.val) hne hcent hnc hsumF
    (fun k => by rw [hcard]; exact hdvd k k.2)
  refine ⟨g, hne, hce, hnc, hcv, fun k => ?_, fun k e he => hτP k e he⟩
  obtain ⟨x, hx, y, hy, h⟩ := hτcomm k
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, g]
  exact h.symm

/-- Order of a stored representative from its power table: `τ^o = 1` and `τ^j ≠ 1` for `0<j<o`
(codes determine permutations and conversely: `hinj`). -/
theorem orderOf_of_table (hinj : ∀ {x y : ℕ} {σ : P D.n}, D.E.PR x σ → D.E.PR y σ → x = y)
    (τ : P D.n) (k o : ℕ)
    (hP : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e))
    (ho : o < D.pw) (hone : (D.PWlit.getD k []).getD o 0 = D.E.idC)
    (hne : ∀ j, 0 < j → j < o → (D.PWlit.getD k []).getD j 0 ≠ D.E.idC) (ho0 : 0 < o) :
    orderOf τ = o := by
  rw [orderOf_eq_iff ho0]
  refine ⟨?_, fun j hj hj0 h1 => ?_⟩
  · apply D.E.pr_unique (x := D.E.idC) _ D.E.idC_pr
    have := hP o ho
    rwa [hone] at this
  · apply hne j hj0 hj
    have h2 : D.E.PR D.E.idC (τ ^ j) := by rw [h1]; exact D.E.idC_pr
    exact hinj (hP j (by omega)) h2


/-- As `orderOf_of_table`, for `o = 2 h` with `h < pw`: `τ^o = τ^h * τ^h` is read off by one code
multiplication. -/
theorem orderOf_of_table_double
    (hinj : ∀ {x y : ℕ} {σ : P D.n}, D.E.PR x σ → D.E.PR y σ → x = y)
    (τ : P D.n) (k h : ℕ)
    (hP : ∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (τ ^ e))
    (hh : h < D.pw)
    (hone : D.E.mc ((D.PWlit.getD k []).getD h 0) ((D.PWlit.getD k []).getD h 0) = D.E.idC)
    (hne : ∀ j, 0 < j → j < 2 * h → j < D.pw → (D.PWlit.getD k []).getD j 0 ≠ D.E.idC)
    (hpw : 2 * h ≤ D.pw) (h0 : 0 < h) : orderOf τ = 2 * h := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, fun j hj hj0 h1 => ?_⟩
  · apply D.E.pr_unique (x := D.E.idC) _ D.E.idC_pr
    have := D.E.mc_pr (hP h hh) (hP h hh)
    rw [hone, ← pow_add] at this
    rwa [two_mul]
  · apply hne j hj0 hj (by omega)
    have h2 : D.E.PR D.E.idC (τ ^ j) := by rw [h1]; exact D.E.idC_pr
    exact hinj (hP j (by omega)) h2

end CFSG.LeanEval.Ore.CertKit
