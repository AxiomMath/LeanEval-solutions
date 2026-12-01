module

public import LeanEval.Ore.Lie.GaussAbstract.Iter
public import LeanEval.Ore.Lie.GaussAbstract.Avoid

/-!
# Abstract propagation across an edge (item I3(C), assembly)

Port of `Lie/F4/GaussH2Prop.lean` to `GaussCore`: from a cell state `V T U` with nonzero `k`-th simple
coordinate we reach a cell state with nonzero `j`-th and `k`-th coordinates, by an `x_j(s)`-step
followed by a `y_k(w)`-step.  The root calculus enters through two hypotheses:
* `H1`: a functional `Φ` (matrix entry) that is affine along `x_j`-conjugation with slope `N ι b`;
* `H2`: after the `y_k(w)`-step the `j`-th coordinate is nonzero off `β` parameters, provided `Φ ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

open Polynomial

variable {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]

/-- One propagation step across the edge `k → j`: from a cell state with nonzero `k`-th coordinate
(and nonzero coordinates in `S`) to a conjugate cell state with nonzero `j`-th, `k`-th and `S`
coordinates. -/
@[expose] def EdgeStep (D : GaussCore G n A) (j k : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ {V T U : G}, V ∈ D.Neg → T ∈ D.Tor → U ∈ D.Pos → ∀ {bk : A k}, bk ≠ 0 → D.Coord k U bk →
    (∀ i ∈ S, ∃ b : A i, b ≠ 0 ∧ D.Coord i U b) →
    ∃ kk V' T' U' : G, kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ D.Neg ∧ T' ∈ D.Tor ∧
      U' ∈ D.Pos ∧ (∃ b, b ≠ 0 ∧ D.Coord k U' b) ∧ (∃ b, b ≠ 0 ∧ D.Coord j U' b) ∧
      ∀ i ∈ S, ∃ b : A i, b ≠ 0 ∧ D.Coord i U' b

theorem propagate_abs_S (D : GaussCore G n A) (hdirt : DirtProp D) {j k : Fin n} (hjk : j ≠ k)
    [Finite (A j)] [Finite (A k)] (S : Finset (Fin n)) (hjS : j ∉ S)
    {L : Type*} [Field L] (ιj : A j →+* L) (ιk : A k →+* L)
    (hιj : Function.Injective ιj) (hιk : Function.Injective ιk)
    (Φ : G → L) (N : L) (hN : N ≠ 0)
    (H1 : ∀ (U : G) (a s : A j) (b : A k), D.Coord k U b →
      Φ (D.x j a * U * D.x j (-s)) = Φ U + ιj a * N * ιk b)
    (β : ℕ)
    (H2 : ∀ (U1 : G) (bk : A k) (bj : A j), U1 ∈ D.Pos → D.Coord k U1 bk → D.Coord j U1 bj →
      bk ≠ 0 → Φ U1 ≠ 0 →
      ∃ B : Finset (A k), B.card ≤ β ∧ ∀ w ∉ B, ∀ c : A j,
        D.Coord j (D.y k (-w) * (U1 * D.x k (-bk)) * D.y k w) c → c ≠ 0)
    (hAj : 3 ≤ Nat.card (A j))
    (hAk : β + 2 + ∑ i ∈ S.erase k, D.bad k i ≤ Nat.card (A k))
    {V T U : G} (hV : V ∈ D.Neg) (hT : T ∈ D.Tor) (hU : U ∈ D.Pos) {bk : A k} (hbk : bk ≠ 0)
    (hC : D.Coord k U bk) (hSb : ∀ i ∈ S, ∃ b : A i, b ≠ 0 ∧ D.Coord i U b) :
    ∃ kk ∈ D.Adj, ∃ V' T' U' : G, kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ D.Neg ∧
      T' ∈ D.Tor ∧ U' ∈ D.Pos ∧ (∃ b, b ≠ 0 ∧ D.Coord k U' b) ∧ (∃ b, b ≠ 0 ∧ D.Coord j U' b) ∧
      ∀ i ∈ S, ∃ b : A i, b ≠ 0 ∧ D.Coord i U' b := by
  classical
  haveI : Fintype (A j) := Fintype.ofFinite _
  haveI : Fintype (A k) := Fintype.ofFinite _
  have hkj : k ≠ j := hjk.symm
  -- Step 1: conjugation by x_j(s)
  obtain ⟨c, n', hn', hVd⟩ := D.neg_decomp j hV
  obtain ⟨ε', hε'⟩ := (D.tor_conj j (inv_mem hT)).1
  obtain ⟨F0, hF0⟩ : ∃ F0 : L, F0 = Φ U := ⟨_, rfl⟩
  have hιε : ιj (ε' : A j) ≠ 0 := (map_ne_zero ιj).2 ε'.ne_zero
  have hιb : ιk bk ≠ 0 := (map_ne_zero ιk).2 hbk
  obtain ⟨P1, hP1⟩ : ∃ P1 : L[X], P1 = Polynomial.C F0 +
      Polynomial.C (F0 * ιj c + ιj (ε' : A j) * N * ιk bk) * X := ⟨_, rfl⟩
  have hP1ne : P1 ≠ 0 := by
    intro h0
    have h1 : P1.coeff 1 = F0 * ιj c + ιj (ε' : A j) * N * ιk bk := by
      rw [hP1]; simp [coeff_C, coeff_X]
    have h2 : P1.coeff 0 = F0 := by rw [hP1]; simp [coeff_C, coeff_X]
    rw [h0, coeff_zero] at h1 h2
    rw [← h2, zero_mul, zero_add] at h1
    exact mul_ne_zero (mul_ne_zero hιε hN) hιb h1.symm
  have hP1deg : P1.natDegree ≤ 1 := by rw [hP1]; compute_degree!
  obtain ⟨s, hsB⟩ : ∃ s : A j, s ∉
      (({-c⁻¹} : Finset (A j)) ∪ Finset.univ.filter fun s : A j => P1.eval (ιj s) = 0) := by
    refine exists_notMem_finset _ ?_
    have h1 : (Finset.univ.filter fun s : A j => P1.eval (ιj s) = 0).card ≤ 1 := by
      calc _ ≤ P1.roots.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun s : A j => ιj s) (fun s hs => ?_) ?_
            · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs
              simp [Multiset.mem_toFinset, mem_roots hP1ne, hs]
            · intro a _ b _ h; exact hιj h
        _ ≤ P1.roots.card := Multiset.toFinset_card_le _
        _ ≤ P1.natDegree := card_roots' P1
        _ ≤ 1 := hP1deg
    have h2 := Finset.card_union_le ({-c⁻¹} : Finset (A j))
      (Finset.univ.filter fun s : A j => P1.eval (ιj s) = 0)
    rw [Finset.card_singleton] at h2
    omega
  have hs1 : s ≠ -c⁻¹ := fun e => hsB (by simp [e])
  have hsP : P1.eval (ιj s) ≠ 0 := fun e => hsB (by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; right; exact e)
  have hν : 1 + s * c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · intro e; apply hs1; field_simp; linear_combination e
  obtain ⟨n'', hn'', hX⟩ := stepX j (U := U) hT hn' hVd hν ε' hε'
  obtain ⟨V1, hV1def⟩ : ∃ V1 : G, V1 = D.y j (c / (1 + s * c)) * n'' := ⟨_, rfl⟩
  obtain ⟨T1, hT1def⟩ : ∃ T1 : G, T1 = T * D.tor j (Units.mk0 (1 + s * c) hν) := ⟨_, rfl⟩
  obtain ⟨U1, hU1def⟩ : ∃ U1 : G,
      U1 = D.x j ((ε' : A j) * (s / (1 + s * c))) * U * D.x j (-s) := ⟨_, rfl⟩
  rw [← hV1def, ← hT1def, ← hU1def] at hX
  have hV1 : V1 ∈ D.Neg := by
    rw [hV1def]; exact mul_mem (D.y_mem_neg j _) (D.negrad_le_neg j hn'')
  have hT1 : T1 ∈ D.Tor := by
    rw [hT1def]; exact mul_mem hT (D.tor_mem_tor j _)
  have hU1p : U1 ∈ D.Pos := by
    rw [hU1def]; exact mul_mem (mul_mem (D.x_mem_pos j _) hU) (D.x_mem_pos j _)
  have hUk1 : D.Coord k U1 bk := by
    rw [hU1def]; exact (hC.x_mul hjk _).mul_x hjk _
  have hΦU1 : Φ U1 ≠ 0 := by
    have h1 := H1 U ((ε' : A j) * (s / (1 + s * c))) s bk hC
    rw [← hU1def, ← hF0] at h1
    rw [h1]
    have hιν : (1 : L) + ιj s * ιj c ≠ 0 := by
      have := (map_ne_zero ιj).2 hν
      simpa using this
    have e : F0 + ιj ((ε' : A j) * (s / (1 + s * c))) * N * ιk bk =
        P1.eval (ιj s) / (1 + ιj s * ιj c) := by
      have : P1.eval (ιj s) = F0 * (1 + ιj s * ιj c) + ιj (ε' : A j) * N * ιk bk * ιj s := by
        rw [hP1]; simp; ring
      rw [this, map_mul, map_div₀, map_add, map_one, map_mul]
      field_simp
    rw [e]
    exact div_ne_zero hsP hιν
  -- Step 2: conjugation by y_k(-c0)
  obtain ⟨c1, n1, hn1, hV1d⟩ := D.neg_decomp k hV1
  obtain ⟨ε, hε⟩ := (D.tor_conj k hT1).2
  obtain ⟨bj1, hj1⟩ := GaussCore.Coord.exists (C := D) (k := j) hU1p
  obtain ⟨B, hBc, hBg⟩ := H2 U1 bk bj1 hU1p hUk1 hj1 hbk hΦU1
  have hCi' : ∀ i ∈ S.erase k, ∃ b' : A i, b' ≠ 0 ∧ D.Coord i U1 b' := by
    intro i hi
    obtain ⟨b, hb, hCb⟩ := hSb i (Finset.mem_of_mem_erase hi)
    have hij : j ≠ i := fun e => hjS (e ▸ Finset.mem_of_mem_erase hi)
    exact ⟨b, hb, by rw [hU1def]; exact (hCb.x_mul hij _).mul_x hij _⟩
  have hBi : ∀ i : Fin n, ∃ B' : Finset (A k), (i ∈ S.erase k → B'.card ≤ D.bad k i ∧
      ∀ (w : A k) (h : G), h ∈ D.Tor → ∀ b' : A k, w ∉ B' →
        ∃ b'' : A i, b'' ≠ 0 ∧ D.Coord i (h⁻¹ * (D.y k (-w) * (U1 * D.x k (-bk)) * D.y k w) * h *
          D.x k b') b'') := by
    intro i
    by_cases hi : i ∈ S.erase k
    · obtain ⟨b', hb', hCb'⟩ := hCi' i hi
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      obtain ⟨B', hB'c, hB'⟩ := hdirt k i hik hUk1 hCb' hb'
      exact ⟨B', fun _ => ⟨hB'c, hB'⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose Bs hBs using hBi
  obtain ⟨w, hwW⟩ : ∃ w : A k, w ∉ (({bk⁻¹} : Finset (A k)) ∪ B ∪ (S.erase k).biUnion Bs) := by
    refine exists_notMem_finset _ ?_
    have h2 := Finset.card_union_le (({bk⁻¹} : Finset (A k)) ∪ B) ((S.erase k).biUnion Bs)
    have h3 := Finset.card_union_le ({bk⁻¹} : Finset (A k)) B
    have h4 : ((S.erase k).biUnion Bs).card ≤ ∑ i ∈ S.erase k, D.bad k i :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i hi => (hBs i hi).1)
    rw [Finset.card_singleton] at h3
    omega
  have hwb : w ≠ bk⁻¹ := fun e => hwW (by simp [e])
  have hwB : w ∉ B := fun e => hwW (by simp [e])
  have hwBs : ∀ i ∈ S.erase k, w ∉ Bs i := fun i hi e => hwW (by
    simp only [Finset.mem_union, Finset.mem_biUnion]; exact Or.inr ⟨i, hi, e⟩)
  have hbw : 1 - bk * w ≠ 0 := by
    intro e; apply hwb; exact eq_inv_of_mul_eq_one_right (by linear_combination -e)
  have hbw' : 1 - w * bk ≠ 0 := by rwa [mul_comm]
  obtain ⟨c0, hc0⟩ : ∃ c0 : A k, c0 = w / (1 - bk * w) := ⟨_, rfl⟩
  have e1 : 1 + bk * c0 = (1 - bk * w)⁻¹ := by rw [hc0]; field_simp; ring
  have hνy : 1 + bk * c0 ≠ 0 := by rw [e1]; exact inv_ne_zero hbw
  have hw' : c0 / (1 + bk * c0) = w := by rw [e1, hc0]; field_simp
  obtain ⟨n3, hn3, hRes⟩ := stepR k hT1 hn1 hV1d hUk1 hνy ε hε
  rw [hw'] at hRes
  obtain ⟨hy, hhy⟩ : ∃ hy : G, hy = D.tor k (Units.mk0 (1 + bk * c0) hνy) := ⟨_, rfl⟩
  rw [← hhy] at hRes
  have hy_tor : hy ∈ D.Tor := by rw [hhy]; exact D.tor_mem_tor k _
  obtain ⟨U2, hU2def⟩ : ∃ U2 : G, U2 = hy⁻¹ * (D.y k (-w) * (U1 * D.x k (-bk)) * D.y k w) * hy *
      D.x k (bk / (1 + bk * c0)) := ⟨_, rfl⟩
  rw [← hU2def] at hRes
  have hq'rad : D.y k (-w) * (U1 * D.x k (-bk)) * D.y k w ∈ D.Rad k := by
    obtain ⟨q0, hq0, hU0⟩ := hUk1
    have hqx : U1 * D.x k (-bk) = q0 := by
      rw [hU0, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
    rw [hqx]
    have := D.conj_rad k (D.y_mem_levi k (-w)) hq0
    have e : (D.y k (-w))⁻¹ = D.y k w := by rw [← GaussCore.y_neg, neg_neg]
    rwa [e] at this
  have hrad2 : hy⁻¹ * (D.y k (-w) * (U1 * D.x k (-bk)) * D.y k w) * hy ∈ D.Rad k := by
    have := D.conj_rad k (D.tor_le_levi k (inv_mem hy_tor)) hq'rad
    simpa using this
  have hU2p : U2 ∈ D.Pos := by
    rw [hU2def]; exact mul_mem (D.rad_le_pos k hrad2) (D.x_mem_pos k _)
  have hb' : bk / (1 + bk * c0) ≠ 0 := div_ne_zero hbk hνy
  have hkk : D.y k (-c0) * D.x j s ∈ D.Adj :=
    mul_mem (D.y_mem_adj k _) (D.x_mem_adj j s)
  refine ⟨D.y k (-c0) * D.x j s, hkk, D.y k (c1 - c0 + (ε : A k) * w) * n3, T1 * hy, U2, ?_,
    mul_mem (D.y_mem_neg k _) (D.negrad_le_neg k hn3), mul_mem hT1 hy_tor, hU2p,
    ⟨bk / (1 + bk * c0), hb', _, hrad2, hU2def⟩, ?_, ?_⟩
  · have hconj : (D.y k (-c0) * D.x j s) * (V * T * U) * (D.y k (-c0) * D.x j s)⁻¹ =
        D.y k (-c0) * (D.x j s * (V * T * U) * D.x j (-s)) * D.y k c0 := by
      simp only [mul_inv_rev, GaussCore.y_neg, GaussCore.x_neg, inv_inv]; group
    rw [hconj, hX, hRes]
  · -- the `j`-coordinate
    obtain ⟨c, hc⟩ := GaussCore.Coord.exists (C := D) (k := j) (D.rad_le_pos k hq'rad)
    have hc0 := hBg w hwB c hc
    obtain ⟨ε2, hε2⟩ := GaussCore.Coord.torus (C := D) (k := j) (T := hy⁻¹) (inv_mem hy_tor)
    have h1 := hε2 _ _ hc
    rw [inv_inv] at h1
    refine ⟨(ε2 : A j) * c, mul_ne_zero ε2.ne_zero hc0, ?_⟩
    rw [hU2def]
    exact GaussCore.Coord.mul_x (C := D) hkj h1 _
  · intro i hi
    by_cases hik : i = k
    · subst hik
      exact ⟨bk / (1 + bk * c0), hb', _, hrad2, hU2def⟩
    · obtain ⟨b'', hb'', hC''⟩ := (hBs i (Finset.mem_erase.2 ⟨hik, hi⟩)).2 w hy hy_tor
        (bk / (1 + bk * c0)) (hwBs i (Finset.mem_erase.2 ⟨hik, hi⟩))
      exact ⟨b'', hb'', by rw [hU2def]; exact hC''⟩

end CFSG.LeanEval.Ore.GaussAbstract
