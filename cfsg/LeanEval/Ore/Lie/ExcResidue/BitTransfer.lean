module

public import LeanEval.Ore.Lie.ExcResidue.BitPivot
public import LeanEval.Ore.Lie.F4.GaussH2Prop
public import CFSG.LieType.Chevalley.Canonical

/-!
# Pivot transfer along an edge at `q = 3` (SORRIED; owner: x-P-torus)

A pivot at `k` gives, after two conjugations (`x_j(s)` then `y_k(w)`, as in `propagate` but without
preserving other coordinates), a pivot at an adjacent node `j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev Polynomial

variable {τ : Tag} {K : Type} [Field K]


/-- Closed check: for `E6`, `E8` adjacent-or-not pairs have `ddeg ≤ 1`. -/
theorem ddeg_E6 : ∀ k i : Fin Tag.E6.rank, i ≠ k →
    ((Finset.range 3).filter fun j : ℕ =>
      (-(Pi.single i 1 : Fin Tag.E6.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈
        rootFinset Tag.E6).card ≤ 1 := by
  decide +kernel

theorem ddeg_E7 : ∀ k i : Fin Tag.E7.rank, i ≠ k →
    ((Finset.range 3).filter fun j : ℕ =>
      (-(Pi.single i 1 : Fin Tag.E7.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈
        rootFinset Tag.E7).card ≤ 1 := by
  decide +kernel

theorem ddeg_E8 : ∀ k i : Fin Tag.E8.rank, i ≠ k →
    ((Finset.range 3).filter fun j : ℕ =>
      (-(Pi.single i 1 : Fin Tag.E8.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈
        rootFinset Tag.E8).card ≤ 1 := by
  decide +kernel

theorem ddeg_le_one (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {k j : Fin τ.rank} (hkj : k ≠ j) :
    ddeg τ k j ≤ 1 := by
  unfold ddeg
  rw [stringDown_neg_single_eq_card hkj.symm]
  rcases hτ with rfl | rfl | rfl
  · exact ddeg_E6 k j hkj.symm
  · exact ddeg_E7 k j hkj.symm
  · exact ddeg_E8 k j hkj.symm

/-- The `U`-side transfer: a `U`-pivot at `k` gives a `U`-pivot at an adjacent `j` (`q = 3`). -/
theorem transfer_U (hU : UnitStr τ K) [Finite K] (hK : Nat.card K = 3)
    {k j : Fin τ.rank} (hkj : k ≠ j) (hadj : AdjRoot τ k j) (hdd : ddeg τ k j ≤ 1)
    {V T U : ModGL τ K} (hV : V ∈ negUnipotent τ K) (hT : T ∈ torusGroup τ K)
    (hUp : U ∈ posUnipotent τ K) {bk : K} (hbk : bk ≠ 0) (hUk : Coord τ K k U bk) :
    ∃ kk ∈ adjointGroup τ K, ∃ V' T' U' : ModGL τ K, V' ∈ negUnipotent τ K ∧
      T' ∈ torusGroup τ K ∧ U' ∈ posUnipotent τ K ∧ kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧
      ∃ b'' : K, b'' ≠ 0 ∧ Coord τ K j U' b'' := by
  classical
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
  have hUk1 : Coord τ K k U1 bk := by
    rw [hU1def]; exact (hUk.x_mul hjk _).mul_x hjk _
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
  obtain ⟨w, hwW⟩ : ∃ w : K, w ∉ ({bk⁻¹} ∪ Bj : Finset K) := by
    refine exists_notMem_finset _ ?_
    have h4 : ({bk⁻¹} ∪ Bj : Finset K).card ≤ 1 + ddeg τ k j :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) hBjc)
    omega
  have hwb : w ≠ bk⁻¹ := fun e => hwW (by simp [e])
  have hwBj : w ∉ Bj := fun e => hwW (by simp [e])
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
  obtain ⟨b'', hb'', hCj⟩ := hBjg w hy hy_tor (bk / (1 + bk * c0)) hwBj
  exact ⟨_, _, _, mul_mem (yUnit_mem_neg k _) (NegRad_le_neg k hn'), mul_mem hT1 hy_tor, hU2p,
    rfl, b'', hb'', by rw [hU2def]; exact hCj⟩

/-! ### The involution `Φ(g) = n0 g⁻¹ n0⁻¹` swapping `V`- and `U`-pivots -/

theorem xUnit_inj' (i : Fin τ.rank) {c c' : K} (e : xUnit τ K i c = xUnit τ K i c') : c = c' := by
  rw [← pinnedX_single, ← pinnedX_single] at e
  exact pinnedX_injective τ K _ e

theorem yUnit_inj' (i : Fin τ.rank) {c c' : K} (e : yUnit τ K i c = yUnit τ K i c') : c = c' := by
  rw [← pinnedX_neg_single, ← pinnedX_neg_single] at e
  exact pinnedX_injective τ K _ e

theorem w0_image_pos : (fun α => w0 τ • α) '' {α | IsRoot τ α ∧ 0 < height α} =
    {α | IsRoot τ α ∧ height α < 0} := by
  ext β
  constructor
  · rintro ⟨α, ⟨hα, hp⟩, rfl⟩
    exact ⟨IsRoot.smul hα _, w0_rev α hα hp⟩
  · rintro ⟨hβ, hn⟩
    refine ⟨w0 τ • β, ⟨IsRoot.smul hβ _, w0_rev.height_smul_pos hβ hn⟩, ?_⟩
    simp only [smul_smul, w0_mul_self, one_smul]

theorem w0_image_neg : (fun α => w0 τ • α) '' {α | IsRoot τ α ∧ height α < 0} =
    {α | IsRoot τ α ∧ 0 < height α} := by
  ext β
  constructor
  · rintro ⟨α, ⟨hα, hn⟩, rfl⟩
    exact ⟨IsRoot.smul hα _, w0_rev.height_smul_pos hα hn⟩
  · rintro ⟨hβ, hp⟩
    refine ⟨w0 τ • β, ⟨IsRoot.smul hβ _, w0_rev β hβ hp⟩, ?_⟩
    simp only [smul_smul, w0_mul_self, one_smul]

theorem map_n0_neg :
    (negUnipotent τ K).map (MulAut.conj (n0 τ K)).toMonoidHom = posUnipotent τ K := by
  have h := (canonical_weyl_root_transport τ K).1 (w0 τ) {α | IsRoot τ α ∧ height α < 0}
    fun α hα => hα.1
  rw [w0_image_neg] at h
  exact h

theorem map_n0_pos :
    (posUnipotent τ K).map (MulAut.conj (n0 τ K)).toMonoidHom = negUnipotent τ K := by
  have h := (canonical_weyl_root_transport τ K).1 (w0 τ) {α | IsRoot τ α ∧ 0 < height α}
    fun α hα => hα.1
  rw [w0_image_pos] at h
  exact h

theorem conj_inv_mem_of_map {G : Type*} [Group G] {A B : Subgroup G} {g : G}
    (h : A.map (MulAut.conj g).toMonoidHom = B) {x : G} (hx : x ∈ B) : g⁻¹ * x * g ∈ A := by
  rw [← h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group]
  exact hy

theorem n0_conj_pos {W : ModGL τ K} (hW : W ∈ posUnipotent τ K) :
    n0 τ K * W * (n0 τ K)⁻¹ ∈ negUnipotent τ K := by
  rw [← map_n0_pos]
  exact ⟨W, hW, by simp [MulAut.conj_apply]⟩

theorem n0inv_conj_pos {W : ModGL τ K} (hW : W ∈ posUnipotent τ K) :
    (n0 τ K)⁻¹ * W * n0 τ K ∈ negUnipotent τ K :=
  conj_inv_mem_of_map map_n0_neg hW

theorem n0inv_conj_neg {W : ModGL τ K} (hW : W ∈ negUnipotent τ K) :
    (n0 τ K)⁻¹ * W * n0 τ K ∈ posUnipotent τ K :=
  conj_inv_mem_of_map map_n0_pos hW

theorem n0_conj_torus {T : ModGL τ K} (hT : T ∈ torusGroup τ K) :
    n0 τ K * T * (n0 τ K)⁻¹ ∈ torusGroup τ K :=
  (Subgroup.mem_normalizer_iff.1 ((canonical_weyl_root_transport τ K).2.2 (w0 τ)) T).1 hT

theorem n0inv_conj_torus {T : ModGL τ K} (hT : T ∈ torusGroup τ K) :
    (n0 τ K)⁻¹ * T * n0 τ K ∈ torusGroup τ K := by
  have := (Subgroup.mem_normalizer_iff.1 (inv_mem ((canonical_weyl_root_transport τ K).2.2
    (w0 τ)))) T
  rw [inv_inv] at this
  exact this.1 hT

theorem n0_mem_adj : n0 τ K ∈ adjointGroup τ K :=
  canonicalRep_mem_adjointGroup (coxeterSystem τ) K (w0 τ)

theorem n0_conj_yUnit (k : Fin τ.rank) (c : K) :
    ∃ b : K, n0 τ K * yUnit τ K k c * (n0 τ K)⁻¹ = xUnit τ K (dlt τ k) b ∧ (c ≠ 0 → b ≠ 0) := by
  have h := (canonical_weyl_root_transport τ K).2.1 (w0 τ) (-Pi.single k 1) (isRoot_neg_single τ k)
  rw [smul_neg, w0_smul_single, neg_neg] at h
  have hy : n0 τ K * yUnit τ K k c * (n0 τ K)⁻¹ ∈ rootSubgroup τ K (Pi.single (dlt τ k) 1) := by
    rw [← h]
    refine ⟨yUnit τ K k c, ?_, by simp [MulAut.conj_apply, n0]⟩
    rw [← pinnedX_neg_single]
    exact mem_rootSubgroup.2 ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := mem_rootSubgroup.1 hy
  rw [pinnedX_single] at hb
  refine ⟨b, hb.symm, fun hc hb0 => hc ?_⟩
  have e1 : yUnit τ K k c = 1 := by
    have e := hb
    rw [hb0, xUnit_zero] at e
    calc yUnit τ K k c = (n0 τ K)⁻¹ * (n0 τ K * yUnit τ K k c * (n0 τ K)⁻¹) * n0 τ K := by group
      _ = 1 := by rw [← e]; group
  exact yUnit_inj' k (e1.trans (yUnit_zero k).symm)

theorem n0inv_conj_xUnit' (j : Fin τ.rank) {b : K} (hb : b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (n0 τ K)⁻¹ * xUnit τ K (dlt τ j) b * n0 τ K = yUnit τ K j c := by
  obtain ⟨c, hc⟩ := n0_inv_conj_xUnit (K := K) j b
  refine ⟨c, fun hc0 => hb ?_, hc⟩
  rw [hc0, yUnit_zero] at hc
  have : xUnit τ K (dlt τ j) b = 1 := by
    calc xUnit τ K (dlt τ j) b = n0 τ K * ((n0 τ K)⁻¹ * xUnit τ K (dlt τ j) b * n0 τ K) *
        (n0 τ K)⁻¹ := by group
      _ = 1 := by rw [hc]; group
  exact xUnit_inj' _ (this.trans (xUnit_zero _).symm)

theorem adjRoot_dlt {k j : Fin τ.rank} (h : AdjRoot τ k j) : AdjRoot τ (dlt τ k) (dlt τ j) := by
  unfold AdjRoot at *
  have h1 := IsRoot.smul h (w0 τ)
  rw [smul_add, w0_smul_single, w0_smul_single] at h1
  have h2 := IsRoot.neg h1
  have e : -(-(Pi.single (dlt τ k) 1 : Fin τ.rank → ℤ) + -Pi.single (dlt τ j) 1) =
      Pi.single (dlt τ k) 1 + Pi.single (dlt τ j) 1 := by abel
  rwa [e] at h2

/-- Uniform in the simply-laced exceptional types `E6, E7, E8`. -/
theorem pivot_transfer_ade (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (hU : UnitStr τ K) [Finite K]
    (hK : Nat.card K = 3) {k j : Fin τ.rank} (hkj : k ≠ j) (hadj : AdjRoot τ k j)
    {V T U : ModGL τ K} (hV : V ∈ negUnipotent τ K) (hT : T ∈ torusGroup τ K)
    (hUp : U ∈ posUnipotent τ K) (hpiv : PivotAt τ K k V U) :
    ∃ kk ∈ adjointGroup τ K, ∃ V' T' U' : ModGL τ K, V' ∈ negUnipotent τ K ∧
      T' ∈ torusGroup τ K ∧ U' ∈ posUnipotent τ K ∧ kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧
      PivotAt τ K j V' U' := by
  rcases hpiv with ⟨c, n, hn, rfl, hc⟩ | ⟨q, b, hq, rfl, hb⟩
  · -- V-side pivot: apply `Φ`, transfer on the `U`-side at `dlt k`, apply `Φ⁻¹`
    obtain ⟨r, hr, hrn⟩ := hn
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hrn
    obtain ⟨b, hbe, hb0⟩ := n0_conj_yUnit (K := K) k (-c)
    have hb0' := hb0 (neg_ne_zero.2 hc)
    set n0' := n0 τ K with hn0
    have hVinv : (yUnit τ K k c * n)⁻¹ = n⁻¹ * yUnit τ K k (-c) := by
      rw [mul_inv_rev, yUnit_neg]
    have hU1 : n0' * (yUnit τ K k c * n)⁻¹ * n0'⁻¹ = r⁻¹ * xUnit τ K (dlt τ k) b := by
      rw [hVinv, ← hbe, ← hrn]
      group
    have hV1 : n0' * U⁻¹ * n0'⁻¹ ∈ negUnipotent τ K := by
      have := n0_conj_pos (inv_mem hUp)
      exact this
    have hT1 : n0' * T⁻¹ * n0'⁻¹ ∈ torusGroup τ K := n0_conj_torus (inv_mem hT)
    have hU1p : n0' * (yUnit τ K k c * n)⁻¹ * n0'⁻¹ ∈ posUnipotent τ K :=
      n0_conj_neg_mem_pos (inv_mem hV)
    have hjk : dlt τ k ≠ dlt τ j := fun e => hkj (dlt_inj e)
    obtain ⟨kk', hkk', V2, T2, U2, hV2, hT2, hU2, hconj, b2, hb2, hCoord⟩ :=
      transfer_U hU hK hjk (adjRoot_dlt hadj) (ddeg_le_one hτ hjk)
        (V := n0' * U⁻¹ * n0'⁻¹) (T := n0' * T⁻¹ * n0'⁻¹)
        (U := n0' * (yUnit τ K k c * n)⁻¹ * n0'⁻¹) hV1 hT1 hU1p
        (bk := b) hb0' ⟨r⁻¹, inv_mem hr, hU1⟩
    obtain ⟨q2, hq2, hU2e⟩ := hCoord
    obtain ⟨c2, hc2, hy⟩ := n0inv_conj_xUnit' (K := K) j (neg_ne_zero.2 hb2)
    rw [← hn0] at hy
    refine ⟨n0'⁻¹ * kk' * n0', ?_, n0'⁻¹ * U2⁻¹ * n0', n0'⁻¹ * T2⁻¹ * n0', n0'⁻¹ * V2⁻¹ * n0',
      n0inv_conj_pos (inv_mem hU2), n0inv_conj_torus (inv_mem hT2),
      n0inv_conj_neg (inv_mem hV2), ?_, Or.inl ⟨c2, n0'⁻¹ * q2⁻¹ * n0', ?_, ?_, hc2⟩⟩
    · exact mul_mem (mul_mem (inv_mem n0_mem_adj) hkk') n0_mem_adj
    · have h2 : V2 * T2 * U2 = kk' * (n0' * (yUnit τ K k c * n * T * U)⁻¹ * n0'⁻¹) * kk'⁻¹ := by
        rw [← hconj]; group
      have h3 : n0'⁻¹ * U2⁻¹ * n0' * (n0'⁻¹ * T2⁻¹ * n0') * (n0'⁻¹ * V2⁻¹ * n0') =
          n0'⁻¹ * (V2 * T2 * U2)⁻¹ * n0' := by group
      rw [h3, h2]; group
    · exact ⟨q2⁻¹, inv_mem hq2, by simp [MulAut.conj_apply, hn0]⟩
    · rw [hU2e, ← hy]
      have e : (xUnit τ K (dlt τ j) b2)⁻¹ = xUnit τ K (dlt τ j) (-b2) := (xUnit_neg _ _).symm
      simp only [mul_inv_rev, e]
      group
  · obtain ⟨kk, hkk, V', T', U', hV', hT', hU', he, b'', hb'', hC⟩ :=
      transfer_U hU hK hkj hadj (ddeg_le_one hτ hkj) hV hT hUp hb ⟨q, hq, rfl⟩
    exact ⟨kk, hkk, V', T', U', hV', hT', hU', he, Or.inr (by
      obtain ⟨q', hq', hq''⟩ := hC
      exact ⟨q', b'', hq', hq'', hb''⟩)⟩

theorem pivot_transfer (hτ : τ = .E6 ∨ τ = .E8) (hU : UnitStr τ K) [Finite K]
    (hK : Nat.card K = 3) {k j : Fin τ.rank} (hkj : k ≠ j) (hadj : AdjRoot τ k j)
    {V T U : ModGL τ K} (hV : V ∈ negUnipotent τ K) (hT : T ∈ torusGroup τ K)
    (hUp : U ∈ posUnipotent τ K) (hpiv : PivotAt τ K k V U) :
    ∃ kk ∈ adjointGroup τ K, ∃ V' T' U' : ModGL τ K, V' ∈ negUnipotent τ K ∧
      T' ∈ torusGroup τ K ∧ U' ∈ posUnipotent τ K ∧ kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧
      PivotAt τ K j V' U' :=
  pivot_transfer_ade (by rcases hτ with h | h <;> simp [h]) hU hK hkj hadj hV hT hUp hpiv

end CFSG.LeanEval.Ore.ExcResidue
