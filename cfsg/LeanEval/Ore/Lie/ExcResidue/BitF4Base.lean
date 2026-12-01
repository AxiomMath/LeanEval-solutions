module

public import LeanEval.Ore.Lie.ExcResidue.BitFinal

/-!
# F4(3): the F4 versions of the base layer of pivot existence

* (a) `exists_low_aux_F4`, `height_one_aux_F4`: root-system facts by `decide +kernel`.
* (b) `rad_ent_zero_gen`, `pivot_of_level1_gen`, `Sp2_of_rad_gen`: copies of the E6/E8 lemmas whose ADE
  hypothesis is replaced by `height_one_aux` as a hypothesis; `_F4` specialisations.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

theorem exists_low_aux_F4 :
    ∀ γ ∈ rootFinset Tag.F4, 2 ≤ height γ →
      ∃ i : Fin Tag.F4.rank, (-(Pi.single i 1 : Fin Tag.F4.rank → ℤ)) + γ ∈ rootFinset Tag.F4 := by
  decide +kernel

theorem height_one_aux_F4 :
    ∀ γ ∈ rootFinset Tag.F4, height γ = 1 → ∃ i : Fin Tag.F4.rank, γ = Pi.single i 1 := by
  decide +kernel

/-- Radical elements have no coordinate along the simple root. -/
theorem rad_ent_zero_gen (j : Fin τ.rank)
    {a b : Label τ} (hab : wl τ 1 a = wl τ 1 b + ((1 : ℕ) : ℝ))
    (hd : labelWt τ a - labelWt τ b = Pi.single j 1) :
    ∀ q ∈ Rad τ K j, q ∈ lev τ K 1 1 ∧ ent q a b = 0 := by
  have hne := ne_of_wl (s := 1) (le_refl 1) hab
  refine rootSpan_ind _ ⟨one_mem _, ent_one_of_ne hne⟩ ?_ ?_ ?_
  · rintro U V ⟨hU, hU'⟩ ⟨hV, hV'⟩
    refine ⟨mul_mem hU hV, ?_⟩
    rw [ent_mul (le_refl 1) hU hV hab, hU', hV', add_zero]
  · rintro U ⟨hU, hU'⟩
    refine ⟨inv_mem hU, ?_⟩
    rw [ent_inv (le_refl 1) hU hab, hU', neg_zero]
  · rintro γ hγ c
    obtain ⟨hr, hpos, i, hi, hγi⟩ := mem_parabolicRadicalRoots_iff.1 hγ
    have hφ : ((1 : ℕ) : ℝ) ≤ phiS τ 1 γ := by
      rw [phiS_one]; exact_mod_cast hpos
    refine ⟨pinnedX_mem_lev 1 hr hφ c, ?_⟩
    by_contra hne0
    have hE := ent_pinnedX_ne (s := 1) (le_refl 1) hr hφ c hab hne0
    have hsup := entE_support hr hE
    have : γ = Pi.single j 1 := by rw [← hd, hsup]; abel
    apply hγi
    rw [this]
    have : i ≠ j := fun e => hi (by simp [e])
    simp [Pi.single_apply, this]

/-- A nonzero level-one coordinate is a pivot. -/
theorem pivot_of_level1_gen (hh1 : ∀ γ ∈ rootFinset τ, height γ = 1 → ∃ i : Fin τ.rank, γ = Pi.single i 1)
    {U : ModGL τ K}
    (hU : U ∈ Sp τ K 1 1) {a b : Label τ} (hab : wl τ 1 a = wl τ 1 b + ((1 : ℕ) : ℝ))
    (hne : ent U a b ≠ 0) : ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j U b' := by
  obtain ⟨-, hcoord⟩ := sp_coord (s := 1) (m := 1) (le_refl 1) U hU
  obtain ⟨c, e, r⟩ := hcoord a b hab
  have hc : c ≠ 0 := by rintro rfl; apply hne; rw [e]; ring
  set δ := labelWt τ a - labelWt τ b with hδdef
  have hδ : IsRoot τ δ := r hc
  have hsup : labelWt τ a = labelWt τ b + δ := by rw [hδdef]; abel
  have hφ : phiS τ 1 δ = 1 := by
    have := wl_eq_of_labelWt (s := 1) trivial hsup
    rw [hab] at this; push_cast at this; linarith
  have hht : height δ = 1 := by
    rw [phiS_one] at hφ; exact_mod_cast hφ
  obtain ⟨j, hj⟩ := hh1 δ (mem_rootFinset.2 hδ) hht
  obtain ⟨b', hb'⟩ := Coord.exists (k := j) (Sp_one_le_pos hU)
  refine ⟨j, b', ?_, hb'⟩
  rintro rfl
  obtain ⟨q, hq, hUq⟩ := hb'
  rw [xUnit_zero, mul_one] at hUq
  apply hne
  rw [hUq]
  exact (rad_ent_zero_gen j hab hj q hq).2

theorem labelRaises_succ_of_nowit' {m : ℕ} (hm : 1 ≤ m) {U : ModGL τ K} (hU : U ∈ lev τ K 1 m)
    (hnowit : ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + m → ent U a b = 0) :
    LabelRaises (gradeBy (phiS τ 1)) ((m + 1 : ℕ) : ℝ) ((U : Module.End K (RootModule τ K)) - 1) := by
  intro a b hab
  have hlev : gradeBy (phiS τ 1) b + ((m : ℕ) : ℝ) ≤ gradeBy (phiS τ 1) a := hU.1 a b hab
  by_contra hlt
  have hlt := not_le.1 hlt
  have hne : a ≠ b := by
    rintro rfl
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hent : ent U a b ≠ 0 := by rw [← ent_sub_one hne]; exact hab
  obtain ⟨na, hna⟩ := wl_int a
  obtain ⟨nb, hnb⟩ := wl_int b
  unfold wl at hna hnb
  rw [hna, hnb] at hlev hlt
  push_cast at hlev hlt
  have h1 : nb + m ≤ na := by exact_mod_cast hlev
  have h2 : na < nb + ((m + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
  push_cast at h2
  have h3 : na = nb + m := by omega
  exact hent (hnowit a b (by unfold wl; rw [hna, hnb, h3]; push_cast; ring))

/-- Positive unipotents lying in every `Rad k` are in `Sp 2`. -/
theorem Sp2_of_rad_gen (hh1 : ∀ γ ∈ rootFinset τ, height γ = 1 → ∃ i : Fin τ.rank, γ = Pi.single i 1)
    {U : ModGL τ K}
    (hU : U ∈ posUnipotent τ K) (hrad : ∀ k : Fin τ.rank, U ∈ Rad τ K k) : U ∈ Sp τ K 1 2 := by
  have hU1 : U ∈ Sp τ K 1 1 := pos_le_Sp_one hU
  have hlev := Sp_le_lev (s := 1) 1 hU1
  have hnowit : ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + ((1 : ℕ) : ℝ) → ent U a b = 0 := by
    intro a b hab
    by_contra hne
    obtain ⟨-, hcoord⟩ := sp_coord (s := 1) (m := 1) (le_refl 1) U hU1
    obtain ⟨c, e, r⟩ := hcoord a b hab
    have hc : c ≠ 0 := by rintro rfl; apply hne; rw [e]; ring
    set δ := labelWt τ a - labelWt τ b with hδdef
    have hδ : IsRoot τ δ := r hc
    have hsup : labelWt τ a = labelWt τ b + δ := by rw [hδdef]; abel
    have hφ : phiS τ 1 δ = 1 := by
      have := wl_eq_of_labelWt (s := 1) trivial hsup
      rw [hab] at this; push_cast at this; linarith
    have hht : height δ = 1 := by rw [phiS_one] at hφ; exact_mod_cast hφ
    obtain ⟨j, hj⟩ := hh1 δ (mem_rootFinset.2 hδ) hht
    exact hne (rad_ent_zero_gen j hab hj U (hrad j)).2
  exact sp_succ (le_refl 1) hU1 (labelRaises_succ_of_nowit' (le_refl 1) hlev hnowit)


theorem rad_ent_zero_F4 (j : Fin Tag.F4.rank) {a b : Label Tag.F4}
    (hab : wl Tag.F4 1 a = wl Tag.F4 1 b + ((1 : ℕ) : ℝ))
    (hd : labelWt Tag.F4 a - labelWt Tag.F4 b = Pi.single j 1) :
    ∀ q ∈ Rad Tag.F4 K j, q ∈ lev Tag.F4 K 1 1 ∧ ent q a b = 0 :=
  rad_ent_zero_gen j hab hd

theorem pivot_of_level1_F4 {U : ModGL Tag.F4 K} (hU : U ∈ Sp Tag.F4 K 1 1) {a b : Label Tag.F4}
    (hab : wl Tag.F4 1 a = wl Tag.F4 1 b + ((1 : ℕ) : ℝ)) (hne : ent U a b ≠ 0) :
    ∃ (j : Fin Tag.F4.rank) (b' : K), b' ≠ 0 ∧ Coord Tag.F4 K j U b' :=
  pivot_of_level1_gen height_one_aux_F4 hU hab hne

theorem Sp2_of_rad_F4 {U : ModGL Tag.F4 K} (hU : U ∈ posUnipotent Tag.F4 K)
    (hrad : ∀ k : Fin Tag.F4.rank, U ∈ Rad Tag.F4 K k) : U ∈ Sp Tag.F4 K 1 2 :=
  Sp2_of_rad_gen height_one_aux_F4 hU hrad

/-- Transfer along an edge `k → j` with `ddeg ≤ 1` on both the edge and its `dlt`-image. -/
theorem pivot_transfer_gen (hU : UnitStr τ K) [Finite K]
    (hK : Nat.card K = 3) {k j : Fin τ.rank} (hkj : k ≠ j) (hadj : AdjRoot τ k j)
    (hdd : ddeg τ k j ≤ 1) (hdd' : ddeg τ (dlt τ k) (dlt τ j) ≤ 1)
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
      transfer_U hU hK hjk (adjRoot_dlt hadj) hdd'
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
      transfer_U hU hK hkj hadj hdd hV hT hUp hb ⟨q, hq, rfl⟩
    exact ⟨kk, hkk, V', T', U', hV', hT', hU', he, Or.inr (by
      obtain ⟨q', hq', hq''⟩ := hC
      exact ⟨q', b'', hq', hq'', hb''⟩)⟩


/-- **Pivot at some node.**  Every non-central element has a cell conjugate with a pivot at some
node (simply-laced types, any field). -/
theorem pivot_some_gen [Finite K]
    (hdegU : ∀ {U : ModGL τ K}, U ∈ posUnipotent τ K → (∀ k : Fin τ.rank, U ∈ Rad τ K k) → U ≠ 1 →
      ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
        ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b')
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ (k0 : adjointGroup τ K) (V T U : ModGL τ K) (k : Fin τ.rank), V ∈ negUnipotent τ K ∧
      T ∈ torusGroup τ K ∧ U ∈ posUnipotent τ K ∧
      ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U ∧ PivotAt τ K k V U := by
  classical
  obtain ⟨k1, V, hV, T, hT, U, hU, e⟩ := gauss_step1_vtu g hg
  by_cases hany : ∃ k, PivotAt τ K k V U
  · obtain ⟨k, hk⟩ := hany
    exact ⟨k1, V, T, U, k, hV, hT, hU, e, hk⟩
  · push Not at hany
    have hdeg : ∀ k, V ∈ NegRad τ K k ∧ U ∈ Rad τ K k := by
      intro k
      obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp k hV
      obtain ⟨q, hq, b, hUd⟩ := posUnipotent_decomp k hU
      have hc : c = 0 := by
        by_contra h; exact hany k (Or.inl ⟨c, n, hn, hVd, h⟩)
      have hb : b = 0 := by
        by_contra h; exact hany k (Or.inr ⟨q, b, hq, hUd, h⟩)
      exact ⟨by rw [hVd, hc, yUnit_zero, one_mul]; exact hn,
        by rw [hUd, hb, xUnit_zero, mul_one]; exact hq⟩
    -- torus part
    by_cases hnt : ∃ (k : Fin τ.rank) (ε : Kˣ), (∀ x : K, T * xUnit τ K k x * T⁻¹ =
        xUnit τ K k ((ε : K) * x)) ∧ (ε : K) ≠ 1
    · obtain ⟨k, ε, hε, hne⟩ := hnt
      obtain ⟨V', U', hV', hU', hconj, hpiv⟩ :=
        pivotA k (hdeg k).1 hT (hdeg k).2 ε hε hne
      refine ⟨⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1, V', T, U',
        k, hV', hT, hU', ?_, hpiv⟩
      have : ((⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1 * g *
          (⟨xUnit τ K k 1, posUnipotent_le_adjointGroup (xUnit_mem_pos k 1)⟩ * k1)⁻¹ :
            adjointGroup τ K) : ModGL τ K) = xUnit τ K k 1 *
            (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * (xUnit τ K k 1)⁻¹ := by
        simp [mul_assoc]
      have hVd : V = yUnit τ K k 0 * V := by rw [yUnit_zero, one_mul]
      rw [this, e, ← hconj]
    · push Not at hnt
      have hT1 : T = 1 := by
        refine torus_eq_one_of_commute hT (fun j x => ?_)
        obtain ⟨ε, hε⟩ := (torus_conj_xy (τ := τ) (K := K) j hT).1
        have h1 : (ε : K) = 1 := hnt j ε hε
        have h2 : T * xUnit τ K j x * T⁻¹ = xUnit τ K j x := by rw [hε x, h1, one_mul]
        calc T⁻¹ * xUnit τ K j x * T⁻¹⁻¹ = T⁻¹ * xUnit τ K j x * T := by rw [inv_inv]
          _ = T⁻¹ * (T * xUnit τ K j x * T⁻¹) * T := by rw [h2]
          _ = xUnit τ K j x := by group
      subst hT1
      by_cases hU1 : U = 1
      · -- then V ≠ 1; conjugate by n0
        have hV1 : V ≠ 1 := by
          intro hV1
          apply hg
          have : ((k1 * g * k1⁻¹ : adjointGroup τ K) : ModGL τ K) = 1 := by
            rw [e, hV1, hU1]; simp
          have h2 : k1 * g * k1⁻¹ = 1 := Subtype.ext (by simpa using this)
          have : g = 1 := by
            have := congrArg (fun z => k1⁻¹ * z * k1) h2
            simpa [mul_assoc] using this
          rw [this]; exact one_mem _
        set U2 := n0 τ K * V * (n0 τ K)⁻¹ with hU2
        have hU2pos : U2 ∈ posUnipotent τ K := n0_conj_neg_mem_pos hV
        have hdlt : Function.Surjective (dlt τ) := Finite.injective_iff_surjective.1 (dlt_inj (τ := τ))
        have hrad : ∀ k, U2 ∈ Rad τ K k := by
          intro k
          obtain ⟨k', rfl⟩ := hdlt k
          obtain ⟨q, hq, hqV⟩ := (hdeg k').1
          have : U2 = q := by
            rw [hU2, ← hqV]; simp [MulAut.conj_apply, mul_assoc]
          rw [this]; exact hq
        have hU2ne : U2 ≠ 1 := by
          intro h; apply hV1
          have : V = (n0 τ K)⁻¹ * U2 * n0 τ K := by rw [hU2]; group
          rw [this, h]; simp
        obtain ⟨Z, hZ, hZpos, j, b', hb', hC⟩ := hdegU hU2pos hrad hU2ne
        obtain ⟨q, hq, hUq⟩ := hC
        have hZA : Z ∈ adjointGroup τ K := negUnipotent_le_adjointGroup hZ
        have hnA : n0 τ K ∈ adjointGroup τ K := by
          have h : canonicalRep (coxeterSystem τ) K (w0 τ) ∈ adjointGroup τ K :=
            canonicalRep_mem_adjointGroup _ K _
          exact h
        refine ⟨⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1, 1, 1, Z * U2 * Z⁻¹, j, one_mem _, one_mem _, hZpos,
          ?_, Or.inr ⟨q, b', hq, hUq, hb'⟩⟩
        have : ((⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1 * g * (⟨Z, hZA⟩ * ⟨n0 τ K, hnA⟩ * k1)⁻¹ :
            adjointGroup τ K) : ModGL τ K) = Z * n0 τ K *
              (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * (n0 τ K)⁻¹ * Z⁻¹ := by
          simp [mul_assoc]
        rw [this, e, hU1, hU2]
        group
      · obtain ⟨Z, hZ, hZpos, j, b', hb', hC⟩ :=
          hdegU hU (fun k => (hdeg k).2) hU1
        obtain ⟨q, hq, hUq⟩ := hC
        have hZA : Z ∈ adjointGroup τ K := negUnipotent_le_adjointGroup hZ
        refine ⟨⟨Z, hZA⟩ * k1, Z * V * Z⁻¹, 1, Z * U * Z⁻¹, j, ?_, one_mem _, hZpos, ?_,
          Or.inr ⟨q, b', hq, hUq, hb'⟩⟩
        · have hVn : V ∈ negUnipotent τ K := hV
          exact mul_mem (mul_mem hZ hVn) (inv_mem hZ)
        · have : ((⟨Z, hZA⟩ * k1 * g * (⟨Z, hZA⟩ * k1)⁻¹ : adjointGroup τ K) : ModGL τ K) =
              Z * (((k1 * g * k1⁻¹ : adjointGroup τ K)) : ModGL τ K) * Z⁻¹ := by
            simp [mul_assoc]
          rw [this, e]
          group


/-- Combinatorial rigidity: an injective self-map of `Fin 4` preserving the `F4` root pairs
`α_i + α_j` and `α_i + 2 α_j` is the identity. -/
theorem rigid_F4 : ∀ σ : Fin Tag.F4.rank → Fin Tag.F4.rank, Function.Injective σ →
    (∀ i j : Fin Tag.F4.rank, (Pi.single i 1 + Pi.single j 1 : Fin Tag.F4.rank → ℤ) ∈
      rootFinset Tag.F4 →
      (Pi.single (σ i) 1 + Pi.single (σ j) 1 : Fin Tag.F4.rank → ℤ) ∈ rootFinset Tag.F4) →
    (∀ i j : Fin Tag.F4.rank, (Pi.single i 1 + (2 : ℕ) • Pi.single j 1 : Fin Tag.F4.rank → ℤ) ∈
      rootFinset Tag.F4 →
      (Pi.single (σ i) 1 + (2 : ℕ) • Pi.single (σ j) 1 : Fin Tag.F4.rank → ℤ) ∈
        rootFinset Tag.F4) →
    ∀ i, σ i = i := by
  decide +kernel

theorem dlt_pres {τ : Tag} (a b : ℕ) (i j : Fin τ.rank)
    (h : (a • Pi.single i 1 + b • Pi.single j 1 : Fin τ.rank → ℤ) ∈ rootFinset τ) :
    (a • Pi.single (dlt τ i) 1 + b • Pi.single (dlt τ j) 1 : Fin τ.rank → ℤ) ∈ rootFinset τ := by
  have h1 := IsRoot.smul (mem_rootFinset.1 h) (w0 τ)
  rw [smul_add, smul_comm (w0 τ) a, smul_comm (w0 τ) b, w0_smul_single, w0_smul_single] at h1
  have h2 := IsRoot.neg h1
  have e : (a • Pi.single (dlt τ i) 1 + b • Pi.single (dlt τ j) 1 : Fin τ.rank → ℤ) =
      -(a • (-Pi.single (dlt τ i) 1) + b • (-Pi.single (dlt τ j) 1)) := by
    rw [smul_neg, smul_neg]; abel
  rw [mem_rootFinset, e]
  exact h2

theorem dlt_F4 (i : Fin Tag.F4.rank) : dlt Tag.F4 i = i := by
  refine rigid_F4 (dlt Tag.F4) (dlt_inj (τ := Tag.F4)) (fun i j h => ?_) (fun i j h => ?_) i
  · have := dlt_pres (τ := Tag.F4) 1 1 i j (by simpa using h)
    simpa using this
  · have := dlt_pres (τ := Tag.F4) 1 2 i j (by simpa using h)
    simpa using this

theorem ddeg_F4_01 : ddeg Tag.F4 ⟨0, by decide⟩ ⟨1, by decide⟩ ≤ 1 := by
  unfold ddeg
  rw [stringDown_neg_single_eq_card (by decide)]
  decide +kernel

theorem ddeg_F4_12 : ddeg Tag.F4 ⟨1, by decide⟩ ⟨2, by decide⟩ ≤ 1 := by
  unfold ddeg
  rw [stringDown_neg_single_eq_card (by decide)]
  decide +kernel

theorem ddeg_F4_32 : ddeg Tag.F4 ⟨3, by decide⟩ ⟨2, by decide⟩ ≤ 1 := by
  unfold ddeg
  rw [stringDown_neg_single_eq_card (by decide)]
  decide +kernel

/-- The three transfer edges `0 → 1`, `1 → 2`, `3 → 2` of `F4` (target node `α₃`). -/
@[expose] def F4Edge (k j : Fin Tag.F4.rank) : Prop :=
  (k = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩) ∨ (k = ⟨1, by decide⟩ ∧ j = ⟨2, by decide⟩) ∨
    (k = ⟨3, by decide⟩ ∧ j = ⟨2, by decide⟩)

theorem ddeg_F4_edge {k j : Fin Tag.F4.rank} (h : F4Edge k j) : ddeg Tag.F4 k j ≤ 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ddeg_F4_01
  · exact ddeg_F4_12
  · exact ddeg_F4_32

theorem adjRoot_F4_edge {k j : Fin Tag.F4.rank} (h : F4Edge k j) : AdjRoot Tag.F4 k j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact mem_rootFinset.1 (by decide +kernel)

theorem pivot_transfer_F4 (hU : UnitStr Tag.F4 K) [Finite K] (hK : Nat.card K = 3)
    {k j : Fin Tag.F4.rank} (hedge : F4Edge k j)
    {V T U : ModGL Tag.F4 K} (hV : V ∈ negUnipotent Tag.F4 K) (hT : T ∈ torusGroup Tag.F4 K)
    (hUp : U ∈ posUnipotent Tag.F4 K) (hpiv : PivotAt Tag.F4 K k V U) :
    ∃ kk ∈ adjointGroup Tag.F4 K, ∃ V' T' U' : ModGL Tag.F4 K, V' ∈ negUnipotent Tag.F4 K ∧
      T' ∈ torusGroup Tag.F4 K ∧ U' ∈ posUnipotent Tag.F4 K ∧
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ PivotAt Tag.F4 K j V' U' := by
  have hkj : k ≠ j := by
    rintro rfl; rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [Fin.ext_iff]
  refine pivot_transfer_gen hU hK hkj (adjRoot_F4_edge hedge) (ddeg_F4_edge hedge) ?_ hV hT hUp hpiv
  rw [dlt_F4, dlt_F4]
  exact ddeg_F4_edge hedge


theorem two_ne_zero_of_card_three [Finite K] (hK : Nat.card K = 3) : (2 : K) ≠ 0 := by
  intro h2
  obtain ⟨x, hx⟩ : ∃ x : K, x ≠ 0 := ⟨1, one_ne_zero⟩
  have h1 : addOrderOf x ∣ 3 := hK ▸ addOrderOf_dvd_natCard x
  have h3 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by
    rw [two_nsmul]; calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2, zero_mul])
  have : addOrderOf x ∣ 1 := by
    have := Nat.dvd_gcd h1 h3
    simpa using this
  have h4 : addOrderOf x = 1 := Nat.dvd_one.1 this
  exact hx (AddMonoid.addOrderOf_eq_one_iff.1 h4)

/-- One transfer edge, in the bookkeeping form used for the descent to node `α₃`. -/
theorem pivot_move_F4 [Finite K] (hK : Nat.card K = 3) (g : adjointGroup Tag.F4 K)
    {k j : Fin Tag.F4.rank} (hedge : F4Edge k j)
    (h : ∃ (k0 : adjointGroup Tag.F4 K) (V T U : ModGL Tag.F4 K), V ∈ negUnipotent Tag.F4 K ∧
      T ∈ torusGroup Tag.F4 K ∧ U ∈ posUnipotent Tag.F4 K ∧
      ((k0 * g * k0⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) = V * T * U ∧
      PivotAt Tag.F4 K k V U) :
    ∃ (k0 : adjointGroup Tag.F4 K) (V T U : ModGL Tag.F4 K), V ∈ negUnipotent Tag.F4 K ∧
      T ∈ torusGroup Tag.F4 K ∧ U ∈ posUnipotent Tag.F4 K ∧
      ((k0 * g * k0⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) = V * T * U ∧
      PivotAt Tag.F4 K j V U := by
  obtain ⟨k1, V1, T1, U1, hV1, hT1, hU1, e1, hp1⟩ := h
  obtain ⟨kk, hkk, V2, T2, U2, hV2, hT2, hU2, e2, hp2⟩ :=
    pivot_transfer_F4 (unitStr_F4 (two_ne_zero_of_card_three hK)) hK hedge hV1 hT1 hU1 hp1
  refine ⟨⟨kk, hkk⟩ * k1, V2, T2, U2, hV2, hT2, hU2, ?_, hp2⟩
  have : ((⟨kk, hkk⟩ * k1 * g * (⟨kk, hkk⟩ * k1)⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) =
      kk * (((k1 * g * k1⁻¹ : adjointGroup Tag.F4 K)) : ModGL Tag.F4 K) * kk⁻¹ := by
    simp [mul_assoc]
  rw [this, e1, e2]

/-- **Pivot existence at `α₃` for `F4(3)`**, from the degenerate-`U` input `hdegU` (the descent). -/
theorem pivot_exists_F4 [Finite K] (hK : Nat.card K = 3)
    (hdegU : ∀ {U : ModGL Tag.F4 K}, U ∈ posUnipotent Tag.F4 K →
      (∀ k : Fin Tag.F4.rank, U ∈ Rad Tag.F4 K k) → U ≠ 1 →
      ∃ Z ∈ negUnipotent Tag.F4 K, Z * U * Z⁻¹ ∈ posUnipotent Tag.F4 K ∧
        ∃ (j : Fin Tag.F4.rank) (b' : K), b' ≠ 0 ∧ Coord Tag.F4 K j (Z * U * Z⁻¹) b')
    (g : adjointGroup Tag.F4 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 K)) :
    ∃ (k0 : adjointGroup Tag.F4 K) (V T U : ModGL Tag.F4 K), V ∈ negUnipotent Tag.F4 K ∧
      T ∈ torusGroup Tag.F4 K ∧ U ∈ posUnipotent Tag.F4 K ∧
      ((k0 * g * k0⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) = V * T * U ∧
      PivotAt Tag.F4 K ⟨2, by decide⟩ V U := by
  obtain ⟨k0, V, T, U, k, hV, hT, hU, e, hpiv⟩ := pivot_some_gen hdegU g hg
  have h0 : ∃ (k0 : adjointGroup Tag.F4 K) (V T U : ModGL Tag.F4 K), V ∈ negUnipotent Tag.F4 K ∧
      T ∈ torusGroup Tag.F4 K ∧ U ∈ posUnipotent Tag.F4 K ∧
      ((k0 * g * k0⁻¹ : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) = V * T * U ∧
      PivotAt Tag.F4 K k V U := ⟨k0, V, T, U, hV, hT, hU, e, hpiv⟩
  have h2 : (⟨2, by decide⟩ : Fin Tag.F4.rank) = (⟨2, by decide⟩ : Fin Tag.F4.rank) := rfl
  fin_cases k
  · exact pivot_move_F4 hK g (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (pivot_move_F4 hK g (Or.inl ⟨rfl, rfl⟩) h0)
  · exact pivot_move_F4 hK g (Or.inr (Or.inl ⟨rfl, rfl⟩)) h0
  · exact h0
  · exact pivot_move_F4 hK g (Or.inr (Or.inr ⟨rfl, rfl⟩)) h0

/-- The `q = 3` square bit for `F4` at `α₃`, modulo the degenerate-`U` descent. -/
theorem exists_conj_cell_sq_F4_of [Finite K] (hK : Nat.card K = 3)
    (hdegU : ∀ {U : ModGL Tag.F4 K}, U ∈ posUnipotent Tag.F4 K →
      (∀ k : Fin Tag.F4.rank, U ∈ Rad Tag.F4 K k) → U ≠ 1 →
      ∃ Z ∈ negUnipotent Tag.F4 K, Z * U * Z⁻¹ ∈ posUnipotent Tag.F4 K ∧
        ∃ (j : Fin Tag.F4.rank) (b' : K), b' ≠ 0 ∧ Coord Tag.F4 K j (Z * U * Z⁻¹) b')
    (e : Fin Tag.F4.rank → ℤ) (he : InvCartanRow Tag.F4 ⟨2, by decide⟩ e)
    (g : adjointGroup Tag.F4 K) (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 K)) :
    ∃ (k : adjointGroup Tag.F4 K) (cm cp : Fin (nPos Tag.F4) → K) (a : Fin Tag.F4.rank → Kˣ),
      bigCellMat cm a cp =
        natMat Tag.F4 K ((k * g * k⁻¹ : adjointGroup Tag.F4 K).1 :
          Module.End K (RootModule Tag.F4 K)) ∧
      SqBit Tag.F4 K e a := by
  obtain ⟨k0, V, T, U, hV, hT, hU, hg', hpiv⟩ := pivot_exists_F4 hK hdegU g hg
  exact sq_of_pivot hK he g k0 hV hT hU hg' hpiv

end CFSG.LeanEval.Ore.ExcResidue
