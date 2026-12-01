module

public import LeanEval.Ore.Lie.ExcResidue.BitLevels2
public import LeanEval.Ore.Lie.ExcResidue.BitPivot

/-!
# Base case of pivot existence (`s = 1`, simply-laced): lowering by `y_i`-conjugations
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

/-- Root-system fact: every root of height `≥ 2` has a simple root whose subtraction is a root. -/
theorem exists_low_aux (τ : Tag) (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) :
    ∀ γ ∈ rootFinset τ, 2 ≤ height γ →
      ∃ i : Fin τ.rank, (-(Pi.single i 1 : Fin τ.rank → ℤ)) + γ ∈ rootFinset τ := by
  rcases hτ with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Roots of height one are simple. -/
theorem height_one_aux (τ : Tag) (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) :
    ∀ γ ∈ rootFinset τ, height γ = 1 → ∃ i : Fin τ.rank, γ = Pi.single i 1 := by
  rcases hτ with rfl | rfl | rfl | rfl <;> decide +kernel


theorem Sp_mono {m n : ℕ} (h : n ≤ m) : Sp τ K 1 m ≤ Sp τ K 1 n := by
  refine iSup₂_le fun γ hγ => le_iSup₂_of_le γ ⟨hγ.1, le_trans (by exact_mod_cast h) hγ.2⟩ le_rfl

theorem conj_mem_Sp (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (i : Fin τ.rank) {n : ℕ}
    (hn : 1 ≤ n) (w0 : K) :
    ∀ U ∈ Sp τ K 1 (n + 1),
      pinnedX τ K (lowRoot τ 1 i) w0 * U * (pinnedX τ K (lowRoot τ 1 i) w0)⁻¹ ∈ Sp τ K 1 n := by
  set Y := pinnedX τ K (lowRoot τ 1 i) w0 with hY
  refine rootSpan_ind _ (by simpa using one_mem _) ?_ ?_ ?_
  · intro U V hU hV
    have : Y * (U * V) * Y⁻¹ = (Y * U * Y⁻¹) * (Y * V * Y⁻¹) := by group
    rw [this]; exact mul_mem hU hV
  · intro U hU
    have : Y * U⁻¹ * Y⁻¹ = (Y * U * Y⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hU
  · rintro γ ⟨hγ, hφγ⟩ c
    have h2 : (2 : ℝ) ≤ phiS τ 1 γ := le_trans (by exact_mod_cast Nat.succ_le_succ hn) hφγ
    have hgen : pinnedX τ K γ c ∈ Sp τ K 1 (n + 1) :=
      Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem ⟨hγ, hφγ⟩
        (Subgroup.subset_closure ⟨c, rfl⟩))
    have hgen' : pinnedX τ K γ c ∈ Sp τ K 1 n := Sp_mono (Nat.le_succ n) hgen
    rcases lowConj_gen hτ (by simp) i hγ h2 w0 c with ⟨hr, hEq, hN⟩ | ⟨hnr, hEq⟩
    · rw [hEq]
      refine mul_mem ?_ hgen'
      have hφr : phiS τ 1 (lowRoot τ 1 i + γ) = phiS τ 1 γ - 1 := by
        rw [map_add, lowRoot_phi (by simp)]; ring
      exact Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem
        (show lowRoot τ 1 i + γ ∈ {γ | IsRoot τ γ ∧ ((n : ℕ) : ℝ) ≤ phiS τ 1 γ} from
          ⟨hr, by rw [hφr]; push_cast at hφγ; linarith⟩)
        (Subgroup.subset_closure ⟨_, rfl⟩))
    · rw [hEq]; exact hgen'

theorem commConst_cast_ne_zero (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (i : Fin τ.rank) {γ0 : Fin τ.rank → ℤ} (hγ0 : IsRoot τ γ0)
    (h2 : (2 : ℝ) ≤ phiS τ 1 γ0) (hδ : IsRoot τ (lowRoot τ 1 i + γ0)) :
    (((commConst τ (lowRoot τ 1 i) γ0 (1, 1) : ℤ) : K)) ≠ 0 := by
  have hα := lowRoot_isRoot (τ := τ) (s := 1) (by simp) i
  have hαφ := lowRoot_phi (τ := τ) (s := 1) (by simp) i
  have hne : lowRoot τ 1 i ≠ γ0 := by
    intro e; rw [e] at hαφ; linarith
  have hne' : lowRoot τ 1 i ≠ -γ0 := by
    intro e
    have : phiS τ 1 γ0 = 1 := by
      have := congrArg (phiS τ 1) e
      rw [hαφ, map_neg] at this; linarith
    linarith
  have key := (simply_laced_root_commutator_unit.{0} τ hτ hα hγ0 hne hne').1 hδ
  rcases key.1 with h | h <;> rw [h] <;> simp


theorem lowRoot_one (i : Fin τ.rank) : lowRoot τ 1 i = -(Pi.single i 1 : Fin τ.rank → ℤ) := by
  simp [lowRoot]

theorem lowStep_mem_neg (i : Fin τ.rank) (w0 : K) :
    pinnedX τ K (lowRoot τ 1 i) w0 ∈ negUnipotent τ K := by
  rw [lowRoot_one, pinnedX_neg_single]; exact yUnit_mem_neg i w0

/-- One lowering step. -/
theorem lower_step (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {n : ℕ} (hn : 1 ≤ n)
    {U : ModGL τ K} (hU : U ∈ Sp τ K 1 (n + 1)) {a' b' : Label τ}
    (hab' : wl τ 1 a' = wl τ 1 b' + (n + 1 : ℕ)) (hne : ent U a' b' ≠ 0) :
    ∃ (i : Fin τ.rank) (a b : Label τ), wl τ 1 a = wl τ 1 b + n ∧
      ent (pinnedX τ K (lowRoot τ 1 i) 1 * U * (pinnedX τ K (lowRoot τ 1 i) 1)⁻¹) a b ≠ 0 := by
  obtain ⟨-, hcoord⟩ := sp_coord (s := 1) (m := n + 1) (by omega) U hU
  obtain ⟨c, e, r⟩ := hcoord a' b' hab'
  have hc : c ≠ 0 := by rintro rfl; apply hne; rw [e]; ring
  set γ0 := labelWt τ a' - labelWt τ b' with hγ0def
  have hγ0 : IsRoot τ γ0 := r hc
  have hE : entE τ K γ0 a' b' ≠ 0 := right_ne_zero_of_mul (e ▸ hne)
  have hsup0 : labelWt τ a' = labelWt τ b' + γ0 := by rw [hγ0def]; abel
  have hφ0 : phiS τ 1 γ0 = ((n + 1 : ℕ) : ℝ) := by
    have := wl_eq_of_labelWt (s := 1) trivial hsup0
    rw [hab'] at this; linarith
  have h2h : 2 ≤ height γ0 := by
    rw [phiS_one] at hφ0
    have : (height γ0 : ℝ) = (n + 1 : ℕ) := hφ0
    have : height γ0 = (n : ℤ) + 1 := by exact_mod_cast this
    omega
  obtain ⟨i, hi⟩ := exists_low_aux τ hτ γ0 (mem_rootFinset.2 hγ0) h2h
  have hδ : IsRoot τ (lowRoot τ 1 i + γ0) := by
    rw [lowRoot_one]; exact mem_rootFinset.1 hi
  obtain ⟨a, b, hab⟩ := pinnedE_ne_zero (τ := τ) (K := K) (lowRoot τ 1 i + γ0)
  have hsup : labelWt τ a = labelWt τ b + (lowRoot τ 1 i + γ0) := pinnedE_entry hδ hab
  have hwn : wl τ 1 a = wl τ 1 b + n := by
    have := wl_eq_of_labelWt (s := 1) trivial hsup
    rw [map_add, lowRoot_phi (by simp), hφ0] at this
    push_cast at this; linarith
  have hna : labelWt τ a - labelWt τ b = lowRoot τ 1 i + γ0 := by rw [hsup]; abel
  have hrel := (conj_rel (s := 1) hτ (by simp) i hn 1 hγ0 hδ hwn hab' hna hγ0def.symm U hU).2
  have h2phi : (2 : ℝ) ≤ phiS τ 1 γ0 := by
    rw [hφ0]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have hN := commConst_cast_ne_zero (K := K) hτ i hγ0 h2phi hδ
  refine ⟨i, a, b, hwn, fun h0 => ?_⟩
  rw [h0, zero_mul] at hrel
  have : (1 : K) * ((commConst τ (lowRoot τ 1 i) γ0 (1, 1) : ℤ) : K) * ent U a' b' *
      entE τ K (lowRoot τ 1 i + γ0) a b ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hN) hne) hab
  exact this hrel.symm


theorem wl_int (a : Label τ) : ∃ n : ℤ, wl τ 1 a = (n : ℝ) := by
  refine ⟨height (labelWt τ a), ?_⟩
  unfold wl; rw [gradeBy_phiS, phiS_one]

/-- Radical elements have no coordinate along the simple root. -/
theorem rad_ent_zero (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (j : Fin τ.rank)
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

theorem Sp_one_le_pos : Sp τ K 1 1 ≤ posUnipotent τ K := by
  refine iSup₂_le fun γ hγ => le_iSup₂_of_le γ ⟨hγ.1, ?_⟩ le_rfl
  have := hγ.2
  rw [phiS_one] at this
  have : (0 : ℝ) < height γ := by push_cast at this; linarith
  exact_mod_cast this

/-- A nonzero level-one coordinate is a pivot. -/
theorem pivot_of_level1 (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {U : ModGL τ K}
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
  obtain ⟨j, hj⟩ := height_one_aux τ hτ δ (mem_rootFinset.2 hδ) hht
  obtain ⟨b', hb'⟩ := Coord.exists (k := j) (Sp_one_le_pos hU)
  refine ⟨j, b', ?_, hb'⟩
  rintro rfl
  obtain ⟨q, hq, hUq⟩ := hb'
  rw [xUnit_zero, mul_one] at hUq
  apply hne
  rw [hUq]
  exact (rad_ent_zero hτ j hab hj q hq).2

/-- Descent along levels. -/
theorem descent (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) :
    ∀ m : ℕ, 1 ≤ m → ∀ U ∈ Sp τ K 1 m, (∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m ∧ ent U a b ≠ 0) →
      ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
        ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b' := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ n ih =>
    intro _ U hU ⟨a, b, hab, hne⟩
    by_cases hn : n = 0
    · subst hn
      obtain ⟨j, b', hb', hC⟩ := pivot_of_level1 hτ hU (by simpa using hab) hne
      refine ⟨1, one_mem _, by simpa using Sp_one_le_pos hU, j, b', hb', ?_⟩
      simpa using hC
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      obtain ⟨i, a1, b1, hab1, hne1⟩ := lower_step hτ hn1 hU hab hne
      set Y := pinnedX τ K (lowRoot τ 1 i) 1 with hY
      have hYU : Y * U * Y⁻¹ ∈ Sp τ K 1 n := conj_mem_Sp hτ i hn1 1 U hU
      obtain ⟨Z, hZ, hZpos, j, b', hb', hC⟩ := ih hn1 _ hYU ⟨a1, b1, hab1, hne1⟩
      refine ⟨Z * Y, mul_mem hZ (lowStep_mem_neg i 1), ?_, j, b', hb', ?_⟩
      · simpa [mul_assoc] using hZpos
      · simpa [mul_assoc] using hC


theorem Sp_large_eq_one : ∃ M : ℕ, ∀ U ∈ Sp τ K 1 M, U = 1 := by
  obtain ⟨H, hH⟩ := ((finite_setOf_isRoot τ).image height).bddAbove
  refine ⟨H.toNat + 1, ?_⟩
  refine rootSpan_ind _ rfl (fun U V hU hV => by rw [hU, hV, one_mul]) (fun U hU => by rw [hU, inv_one])
    ?_
  rintro γ ⟨hγ, hφ⟩ c
  exfalso
  rw [phiS_one] at hφ
  have h1 : ((H.toNat + 1 : ℕ) : ℤ) ≤ height γ := by exact_mod_cast hφ
  have h2 : height γ ≤ H := hH ⟨γ, hγ, rfl⟩
  have := Int.self_le_toNat H
  push_cast at h1
  omega

/-- **Base of pivot existence.**  A non-trivial element of `Sp 2` has a negative-unipotent conjugate
that is positive with a pivot. -/
theorem exists_pivot_of_Sp (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {U : ModGL τ K}
    (hU : U ∈ Sp τ K 1 2) (hU1 : U ≠ 1) :
    ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
      ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b' := by
  by_contra hno
  have hall : ∀ m : ℕ, 2 ≤ m → U ∈ Sp τ K 1 m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hU
    | succ m hm ih =>
      have hnowit : ¬∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m ∧ ent U a b ≠ 0 :=
        fun hw => hno (descent hτ m (by omega) U ih hw)
      push Not at hnowit
      refine sp_succ (by omega) ih ?_
      intro a b hab
      have hlev : gradeBy (phiS τ 1) b + ((m : ℕ) : ℝ) ≤ gradeBy (phiS τ 1) a :=
        (Sp_le_lev m ih).1 a b hab
      by_contra hlt
      have hlt := not_le.1 hlt
      have hne : a ≠ b := by
        rintro rfl
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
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
  obtain ⟨M, hM⟩ := Sp_large_eq_one (τ := τ) (K := K)
  have : U ∈ Sp τ K 1 M := Sp_mono (le_max_left M 2) (hall (max M 2) (le_max_right M 2))
  exact hU1 (hM U this)


theorem pos_le_Sp_one : posUnipotent τ K ≤ Sp τ K 1 1 := by
  refine iSup₂_le fun γ hγ => le_iSup₂_of_le γ ⟨hγ.1, ?_⟩ le_rfl
  rw [phiS_one]
  have : (1 : ℤ) ≤ height γ := hγ.2
  exact_mod_cast this

theorem labelRaises_succ_of_nowit {m : ℕ} (hm : 1 ≤ m) {U : ModGL τ K} (hU : U ∈ lev τ K 1 m)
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
theorem Sp2_of_rad (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {U : ModGL τ K}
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
    obtain ⟨j, hj⟩ := height_one_aux τ hτ δ (mem_rootFinset.2 hδ) hht
    exact hne (rad_ent_zero hτ j hab hj U (hrad j)).2
  exact sp_succ (le_refl 1) hU1 (labelRaises_succ_of_nowit (le_refl 1) hlev hnowit)

/-- Degenerate positive unipotent: pivot after a negative conjugation. -/
theorem pivot_of_degenerate_U (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {U : ModGL τ K}
    (hU : U ∈ posUnipotent τ K) (hrad : ∀ k : Fin τ.rank, U ∈ Rad τ K k) (hU1 : U ≠ 1) :
    ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
      ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b' :=
  exists_pivot_of_Sp hτ (Sp2_of_rad hτ hU hrad) hU1

end CFSG.LeanEval.Ore.ExcResidue
