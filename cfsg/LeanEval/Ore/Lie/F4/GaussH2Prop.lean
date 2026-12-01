module

public import LeanEval.Ore.Lie.F4.GaussH2Entry
public import LeanEval.Ore.Lie.F4.GaussH2Poly
public import LeanEval.Ore.Lie.F4.GaussH1b

/-!
# H2′ propagation step (owner: lead/step2 worker; uses `GaussH2Entry`, `GaussH2Poly`)

Given `h = V T U` with `b_i ≠ 0` for `i ∈ S`, `k ∈ S`, `j ∉ S`, `α_k+α_j` a root: an `x_j(s)`-step
then a `y_k(w)`-step (both generic) give a conjugate with `b_i ≠ 0` for `i ∈ S ∪ {j}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem Coord.mul_xneg_mem_Rad {k : Fin τ.rank} {U : ModGL τ K} {b : K}
    (h : Coord τ K k U b) : U * xUnit τ K k (-b) ∈ Rad τ K k := by
  obtain ⟨q, hq, rfl⟩ := h
  have : q * xUnit τ K k b * xUnit τ K k (-b) = q := by rw [xUnit_neg]; group
  rwa [this]

theorem propagate (hU : UnitStr τ K) [Finite K] (hq : max 3 (1 + Dsum τ) < Nat.card K)
    {h : ModGL τ K} (hh : h ∈ adjointGroup τ K) {S : Finset (Fin τ.rank)} (hS : GoodAt h S)
    {k j : Fin τ.rank} (hk : k ∈ S) (hj : j ∉ S) (hkj : k ≠ j) (hadj : AdjRoot τ k j) :
    ∃ kk ∈ adjointGroup τ K, GoodAt (kk * h * kk⁻¹) (insert j S) := by
  classical
  obtain ⟨V, T, U, hV, hT, hUp, rfl, hC⟩ := hS
  obtain ⟨bk, hbk, hUk⟩ := hC k hk
  have hjk : j ≠ k := hkj.symm
  have hadj' : AdjRoot τ j k := adjRoot_comm hadj
  -- Step 1: conjugation by x_j(s)
  obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hV
  obtain ⟨ε', hε'⟩ := (torus_conj_xy j (inv_mem hT)).1
  obtain ⟨N1, hN1, hF1⟩ := Fjk_xconj hU hjk hadj'
  obtain ⟨F0, hF0⟩ : ∃ F0 : K, F0 = Fjk τ K j k U := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : K[X], P1 = C F0 + C (F0 * c + (ε' : K) * N1 * bk) * X := ⟨_, rfl⟩
  have hP1ne : P1 ≠ 0 := by
    intro h0
    have h1 : P1.coeff 1 = F0 * c + (ε' : K) * N1 * bk := by
      rw [hP1]; simp [coeff_C, coeff_X]
    have h2 : P1.coeff 0 = F0 := by rw [hP1]; simp [coeff_C, coeff_X]
    rw [h0, coeff_zero] at h1 h2
    rw [← h2] at h1
    have : (ε' : K) * N1 * bk ≠ 0 := mul_ne_zero (mul_ne_zero ε'.ne_zero hN1) hbk
    apply this
    rw [zero_mul, zero_add] at h1
    exact h1.symm
  have hP1deg : P1.natDegree ≤ 1 := by rw [hP1]; compute_degree!
  obtain ⟨s, hsB⟩ : ∃ s : K, s ∉ ({-c⁻¹} ∪ P1.roots.toFinset : Finset K) := by
    refine exists_notMem_finset _ ?_
    have h1 : P1.roots.toFinset.card ≤ 1 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P1).trans hP1deg)
    have h2 : ({-c⁻¹} ∪ P1.roots.toFinset : Finset K).card ≤ 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega
    omega
  have hs1 : s ≠ -c⁻¹ := fun e => hsB (by simp [e])
  have hsP : P1.eval s ≠ 0 := fun e => hsB (by
    simp only [Finset.mem_union]; right
    exact Multiset.mem_toFinset.2 ((mem_roots hP1ne).2 e))
  have hν : 1 + s * c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · intro e; apply hs1; field_simp; linear_combination e
  have hsPe : P1.eval s = F0 * (1 + s * c) + (ε' : K) * N1 * bk * s := by
    rw [hP1]; simp; ring
  obtain ⟨n'', hn'', hX⟩ := stepX j (U := U) hT hn hVd hν ε' hε'
  obtain ⟨V1, hV1def⟩ : ∃ V1 : ModGL τ K, V1 = yUnit τ K j (c / (1 + s * c)) * n'' := ⟨_, rfl⟩
  obtain ⟨T1, hT1def⟩ : ∃ T1 : ModGL τ K,
      T1 = T * torusElt τ K j (Units.mk0 (1 + s * c) hν) := ⟨_, rfl⟩
  obtain ⟨U1, hU1def⟩ : ∃ U1 : ModGL τ K,
      U1 = xUnit τ K j ((ε' : K) * (s / (1 + s * c))) * U * xUnit τ K j (-s) := ⟨_, rfl⟩
  rw [← hV1def, ← hT1def, ← hU1def] at hX
  have hV1 : V1 ∈ negUnipotent τ K := by
    rw [hV1def]; exact mul_mem (yUnit_mem_neg j _) (NegRad_le_neg j hn'')
  have hT1 : T1 ∈ torusGroup τ K := by
    rw [hT1def]; exact mul_mem hT (torusElt_mem_torusGroup j _)
  have hU1p : U1 ∈ posUnipotent τ K := by
    rw [hU1def]; exact mul_mem (mul_mem (xUnit_mem_pos j _) hUp) (xUnit_mem_pos j _)
  have hCi : ∀ i ∈ S, ∀ b : K, Coord τ K i U b → Coord τ K i U1 b := by
    intro i hi b hb
    have hji : j ≠ i := fun e => hj (e ▸ hi)
    rw [hU1def]
    exact (hb.x_mul hji _).mul_x hji _
  have hUk1 : Coord τ K k U1 bk := hCi k hk bk hUk
  have hFU1 : Fjk τ K j k U1 ≠ 0 := by
    have h1 := hF1 U ((ε' : K) * (s / (1 + s * c))) s bk hUk
    rw [← hU1def, ← hF0] at h1
    rw [h1]
    have : F0 + (ε' : K) * (s / (1 + s * c)) * N1 * bk = P1.eval s / (1 + s * c) := by
      rw [hsPe]; field_simp
    rw [this]
    exact div_ne_zero hsP hν
  -- Step 2: conjugation by y_k(-c0)
  obtain ⟨c1, n1, hn1, hV1d⟩ := negUnipotent_decomp k hV1
  obtain ⟨ε, hε⟩ := (torus_conj_xy k hT1).2
  obtain ⟨bj1, hj1⟩ := Coord.exists (k := j) hU1p
  obtain ⟨Nc, hNc, hcol⟩ := (Fmat_col_neg hU hjk).1 hadj'
  obtain ⟨N2, hN2, hent⟩ := entry_mul_xk_neg hU hjk hadj'
  obtain ⟨R, hRd, hRev, hR0, hR1⟩ :=
    y_conj_coord_poly (K := K) (k := k) (i := j) hjk (natMat τ K ((U1 * xUnit τ K k (-bk) : ModGL τ K) :
      Module.End K (RootModule τ K)))
  have hjq : Coord τ K j (U1 * xUnit τ K k (-bk)) bj1 := hj1.mul_x hkj _
  have hentry := hent U1 bk bj1 hUk1 hj1
  have hR1' : R.coeff 1 = Nc * (Fjk τ K j k U1 - bk * N2 * bj1) := by
    rw [hR1, ← hentry, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, Fmat_row_h hjk, zero_mul, Finset.sum_const_zero, sub_zero]
    simp [mul_comm]
  have hR0' : R.coeff 0 = bj1 := by
    rw [hR0]; exact hjq.E
  have hRne : R ≠ 0 := by
    intro h0
    by_cases hb : bj1 = 0
    · have : R.coeff 1 = Nc * Fjk τ K j k U1 := by rw [hR1', hb]; ring
      rw [h0, coeff_zero] at this
      exact mul_ne_zero hNc hFU1 this.symm
    · rw [h0, coeff_zero] at hR0'
      exact hb hR0'.symm
  have hRE : ∀ w : K, Ecoord τ K j (yUnit τ K k (-w) * (U1 * xUnit τ K k (-bk)) * yUnit τ K k w) =
      R.eval w := by
    intro w
    rw [← hRev w]
    simp only [Ecoord, idxH, idxNeg, Ymat, Units.val_mul, map_mul]
  obtain ⟨Bj, hBjc, hBjg⟩ := coord_after_R_poly k j hjk hUk1 hRne hRd hRE
  have hBi : ∀ i : Fin τ.rank, ∃ B : Finset K, B.card ≤ ddeg τ k i ∧
      (i ∈ S → i ≠ k → ∀ (w : K) (h : ModGL τ K), h ∈ torusGroup τ K → ∀ b' : K, w ∉ B →
        ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K i (h⁻¹ * (yUnit τ K k (-w) * (U1 * xUnit τ K k (-bk)) *
          yUnit τ K k w) * h * xUnit τ K k b') b'') := by
    intro i
    by_cases hi : i ∈ S ∧ i ≠ k
    · obtain ⟨bi, hbi, hUi⟩ := hC i hi.1
      obtain ⟨B, hBc, hBg⟩ := coord_after_R' k i hi.2 hUk1 (hCi i hi.1 bi hUi) hbi
      exact ⟨B, hBc, fun _ _ => hBg⟩
    · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBc hBg using hBi
  obtain ⟨w, hwW⟩ : ∃ w : K, w ∉ ({bk⁻¹} ∪ Bj ∪ (S.erase k).biUnion B : Finset K) := by
    refine exists_notMem_finset _ ?_
    have h1 : ((S.erase k).biUnion B).card ≤ ∑ i ∈ S.erase k, ddeg τ k i :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hBc i)
    have h2 : ddeg τ k j + ∑ i ∈ S.erase k, ddeg τ k i ≤ Dsum τ := by
      have hjn : j ∉ S.erase k := fun h' => hj (Finset.mem_of_mem_erase h')
      rw [← Finset.sum_insert hjn]
      refine le_trans (Finset.sum_le_sum_of_subset ?_) (sum_ddeg_le_Dsum k)
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simp [hjk]
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact (Finset.mem_erase.1 hi').1
    have h4 : ({bk⁻¹} ∪ Bj ∪ (S.erase k).biUnion B : Finset K).card ≤
        1 + ddeg τ k j + ∑ i ∈ S.erase k, ddeg τ k i := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (by simp) hBjc)) h1
    omega
  have hwb : w ≠ bk⁻¹ := fun e => hwW (by simp [e])
  have hwBj : w ∉ Bj := fun e => hwW (by simp [e])
  have hwBi : ∀ i ∈ S, i ≠ k → w ∉ B i := fun i hi hik e => hwW (by
    simp only [Finset.mem_union]; right
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hik, hi⟩, e⟩)
  have hbw : 1 - bk * w ≠ 0 := by
    intro e; apply hwb; field_simp; linear_combination -e
  have hbw' : 1 - w * bk ≠ 0 := by rwa [mul_comm]
  obtain ⟨c0, hc0⟩ : ∃ c0 : K, c0 = w / (1 - bk * w) := ⟨_, rfl⟩
  have e1 : 1 + bk * c0 = (1 - bk * w)⁻¹ := by rw [hc0]; field_simp; ring
  have hνy : 1 + bk * c0 ≠ 0 := by rw [e1]; exact inv_ne_zero hbw
  have hw' : c0 / (1 + bk * c0) = w := by rw [e1, hc0]; field_simp
  obtain ⟨n', hn', hRes⟩ := stepR k hT1 hn1 hV1d hUk1 hνy ε hε
  rw [hw'] at hRes
  obtain ⟨hy, hhy⟩ : ∃ hy : ModGL τ K, hy = torusElt τ K k (Units.mk0 (1 + bk * c0) hνy) :=
    ⟨_, rfl⟩
  rw [← hhy] at hRes
  have hy_tor : hy ∈ torusGroup τ K := by rw [hhy]; exact torusElt_mem_torusGroup k _
  obtain ⟨U2, hU2def⟩ : ∃ U2 : ModGL τ K, U2 = hy⁻¹ * (yUnit τ K k (-w) *
      (U1 * xUnit τ K k (-bk)) * yUnit τ K k w) * hy * xUnit τ K k (bk / (1 + bk * c0)) :=
    ⟨_, rfl⟩
  rw [← hU2def] at hRes
  have hq'rad : yUnit τ K k (-w) * (U1 * xUnit τ K k (-bk)) * yUnit τ K k w ∈ Rad τ K k := by
    have := conj_mem_Rad (yUnit_mem_levi k (-w)) hUk1.mul_xneg_mem_Rad
    have e : (yUnit τ K k (-w))⁻¹ = yUnit τ K k w := by rw [← yUnit_neg, neg_neg]
    rwa [e] at this
  have hrad2 : hy⁻¹ * (yUnit τ K k (-w) * (U1 * xUnit τ K k (-bk)) * yUnit τ K k w) * hy ∈
      Rad τ K k := conj_inv_mem_Rad (torus_mem_levi hy_tor) hq'rad
  have hU2p : U2 ∈ posUnipotent τ K := by
    rw [hU2def]; exact mul_mem (Rad_le_pos k hrad2) (xUnit_mem_pos k _)
  have hkk : yUnit τ K k (-c0) * xUnit τ K j s ∈ adjointGroup τ K :=
    mul_mem (yUnit_mem_adjointGroup k _) (xUnit_mem_adjointGroup j s)
  refine ⟨yUnit τ K k (-c0) * xUnit τ K j s, hkk, ?_⟩
  have hconj : (yUnit τ K k (-c0) * xUnit τ K j s) * (V * T * U) *
      (yUnit τ K k (-c0) * xUnit τ K j s)⁻¹ =
      yUnit τ K k (-c0) * (xUnit τ K j s * (V * T * U) * xUnit τ K j (-s)) * yUnit τ K k c0 := by
    simp only [mul_inv_rev, yUnit_neg, xUnit_neg, inv_inv]; group
  rw [hconj, hX, hRes]
  have hb' : bk / (1 + bk * c0) ≠ 0 := div_ne_zero hbk hνy
  refine ⟨yUnit τ K k (c1 - c0 + (ε : K) * w) * n', T1 * hy, U2,
    mul_mem (yUnit_mem_neg k _) (NegRad_le_neg k hn'), mul_mem hT1 hy_tor, hU2p, rfl, ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hiS
  · obtain ⟨b'', hb'', hCj⟩ := hBjg w hy hy_tor (bk / (1 + bk * c0)) hwBj
    exact ⟨b'', hb'', by rw [hU2def]; exact hCj⟩
  · by_cases hik : i = k
    · subst hik
      exact ⟨bk / (1 + bk * c0), hb', _, hrad2, hU2def⟩
    · obtain ⟨b'', hb'', hCi'⟩ := hBg i hiS hik w hy hy_tor (bk / (1 + bk * c0)) (hwBi i hiS hik)
      exact ⟨b'', hb'', by rw [hU2def]; exact hCi'⟩

end CFSG.LeanEval.Ore.Chev
