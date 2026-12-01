module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfLead
public import LeanEval.Ore.Lie.F4.GaussH2LvlAux
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite
public import CFSG.LieType.Chevalley.RootCommutator

/-!
# Level calculus on a unipotent radical (exceptional residue, wave 2, pivot existence)

For a sign `s = ±1` let `φ = s • height`.  `lev m` is the subgroup of elements `U` with `U - 1`
raising `φ`-weight by `≥ m`.  Root elements `x_γ(c)` with `φ γ = k ≥ 1` have shift-`k` entries
`c * E_γ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

/-- The grading `φ = s • height` into `ℝ`. -/
@[expose] def phiS (τ : Tag) (s : ℤ) : (Fin τ.rank → ℤ) →+ ℝ := s • htHom τ

theorem phiS_apply (s : ℤ) (v : Fin τ.rank → ℤ) : phiS τ s v = (s : ℝ) * (height v : ℝ) := by
  simp [phiS, htHom]

theorem gradeBy_phiS (s : ℤ) (a : Label τ) :
    gradeBy (phiS τ s) a = phiS τ s (labelWt τ a) := by
  rcases a with i | α <;> rfl

/-- The weight of a label. -/
@[expose] def wl (τ : Tag) (s : ℤ) (a : Label τ) : ℝ := gradeBy (phiS τ s) a

/-- Level subgroups. -/
@[expose] def lev (τ : Tag) (K : Type) [Field K] (s : ℤ) (m : ℕ) : Subgroup (ModGL τ K) :=
  labelRaisingSubgroup τ K (gradeBy (phiS τ s)) (m : ℝ) (Nat.cast_nonneg m)

/-- The matrix entry. -/
@[expose] def ent (U : ModGL τ K) (a b : Label τ) : K :=
  (U : Module.End K (RootModule τ K)) (Finsupp.single b 1) a

variable {s : ℤ}

theorem ent_one_of_ne {a b : Label τ} (h : a ≠ b) : ent (1 : ModGL τ K) a b = 0 := by
  simp [ent, Finsupp.single_apply, h]

theorem ent_sub_one {U : ModGL τ K} {a b : Label τ} (h : a ≠ b) :
    ((U : Module.End K (RootModule τ K)) - 1) (Finsupp.single b 1) a = ent U a b := by
  simp [ent, Finsupp.single_apply, h]

theorem lev_ent_zero {m : ℕ} {U : ModGL τ K} (hU : U ∈ lev τ K s m) {a b : Label τ}
    (hlt : wl τ s a < wl τ s b + m) (hab : a ≠ b) : ent U a b = 0 := by
  rw [← ent_sub_one hab]
  exact hU.1.apply_eq_zero_of_lt a b hlt

theorem ne_of_wl {m : ℕ} (hm : 1 ≤ m) {a b : Label τ} (h : wl τ s a = wl τ s b + m) : a ≠ b := by
  rintro rfl
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem ent_mul {m : ℕ} (hm : 1 ≤ m) {U V : ModGL τ K} (hU : U ∈ lev τ K s m)
    (hV : V ∈ lev τ K s m) {a b : Label τ} (hab : wl τ s a = wl τ s b + m) :
    ent (U * V) a b = ent U a b + ent V a b := by
  have hne := ne_of_wl hm hab
  rw [← ent_sub_one hne, ← ent_sub_one hne, ← ent_sub_one hne]
  have e : ((U * V : ModGL τ K) : Module.End K (RootModule τ K)) - 1 =
      ((U : Module.End K (RootModule τ K)) - 1) * ((V : Module.End K (RootModule τ K)) - 1) +
        (((U : Module.End K (RootModule τ K)) - 1) + ((V : Module.End K (RootModule τ K)) - 1)) := by
    rw [Units.val_mul]; noncomm_ring
  rw [e, LinearMap.add_apply, Finsupp.add_apply, LinearMap.add_apply, Finsupp.add_apply]
  have h2 : LabelRaises (gradeBy (phiS τ s)) ((m : ℝ) + m)
      (((U : Module.End K (RootModule τ K)) - 1) * ((V : Module.End K (RootModule τ K)) - 1)) :=
    hU.1.mul hV.1
  have hz := h2.apply_eq_zero_of_lt a b (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold wl at hab
    linarith)
  rw [hz, zero_add]

theorem ent_inv {m : ℕ} (hm : 1 ≤ m) {U : ModGL τ K} (hU : U ∈ lev τ K s m) {a b : Label τ}
    (hab : wl τ s a = wl τ s b + m) : ent U⁻¹ a b = - ent U a b := by
  have h1 := ent_mul hm hU (inv_mem hU) hab
  rw [mul_inv_cancel, ent_one_of_ne (ne_of_wl hm hab)] at h1
  linear_combination -h1


theorem pinnedX_mem_lev (m : ℕ) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (h : (m : ℝ) ≤ phiS τ s γ) (c : K) : pinnedX τ K γ c ∈ lev τ K s m := by
  refine ⟨labelRaises_pinnedX_sub_one_gradeBy (phiS τ s) (Nat.cast_nonneg m) hγ h c, ?_⟩
  have : (((pinnedX τ K γ c)⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) =
      pinnedX τ K γ (-c) := by rw [pinnedX_neg]
  show LabelRaises (gradeBy (phiS τ s)) (m : ℝ)
    ((((pinnedX τ K γ c)⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) - 1)
  rw [this]
  exact labelRaises_pinnedX_sub_one_gradeBy (phiS τ s) (Nat.cast_nonneg m) hγ h (-c)

/-- The entry of `E_γ`. -/
@[expose] def entE (τ : Tag) (K : Type) [Field K] (γ : Fin τ.rank → ℤ) (a b : Label τ) : K :=
  pinnedE τ K γ (Finsupp.single b 1) a

theorem entE_support {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) {a b : Label τ}
    (h : entE τ K γ a b ≠ 0) : labelWt τ a = labelWt τ b + γ := pinnedE_entry hγ h

theorem wl_eq_of_labelWt (hs : True) {a b : Label τ} {γ : Fin τ.rank → ℤ}
    (h : labelWt τ a = labelWt τ b + γ) : wl τ s a = wl τ s b + phiS τ s γ := by
  unfold wl
  rw [gradeBy_phiS, gradeBy_phiS, h, map_add]

theorem ent_pinnedX_eq (k : ℕ) (hk : 1 ≤ k) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (hφ : phiS τ s γ = k) (c : K) {a b : Label τ} (hab : wl τ s a = wl τ s b + k) :
    ent (pinnedX τ K γ c) a b = c * entE τ K γ a b := by
  have hne := ne_of_wl hk hab
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold ent entE
  rw [pinnedX_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    LinearMap.add_apply, Finsupp.add_apply]
  have h0 : pinnedCoeff τ K γ 0 (Finsupp.single b 1) a = 0 := by
    rw [pinnedCoeff_zero]; simp [Finsupp.single_apply, hne]
  have h1 : pinnedCoeff τ K γ 1 = pinnedE τ K γ := pinnedCoeff_one τ K γ
  have hz : ∀ j : ℕ, 2 ≤ j → pinnedCoeff τ K γ j (Finsupp.single b 1) a = 0 := by
    intro j hj
    by_contra hne'
    have := mapsLabelWt_pinnedCoeff (τ := τ) (K := K) hγ (k := j) (by omega) a b hne'
    have h2 := wl_eq_of_labelWt (s := s) trivial this
    rw [map_nsmul, hφ, hab] at h2
    simp only [nsmul_eq_mul] at h2
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  rw [h0, hz 2 le_rfl, hz 3 (by norm_num), h1]
  ring

theorem ent_pinnedX_gt (m : ℕ) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (hφ : ((m + 1 : ℕ) : ℝ) ≤ phiS τ s γ) (c : K) {a b : Label τ}
    (hlt : wl τ s a < wl τ s b + (m + 1 : ℕ)) (hab : a ≠ b) : ent (pinnedX τ K γ c) a b = 0 :=
  lev_ent_zero (pinnedX_mem_lev (s := s) (m + 1) hγ hφ c) hlt hab


theorem lev_mono {m n : ℕ} (h : n ≤ m) : lev τ K s m ≤ lev τ K s n :=
  fun _ hU => ⟨hU.1.mono (by exact_mod_cast h), hU.2.mono (by exact_mod_cast h)⟩

/-- `φ`-level subgroup generated by root elements. -/
@[expose] def Sp (τ : Tag) (K : Type) [Field K] (s : ℤ) (m : ℕ) : Subgroup (ModGL τ K) :=
  rootSpan τ K {γ | IsRoot τ γ ∧ (m : ℝ) ≤ phiS τ s γ}

theorem Sp_le_lev (m : ℕ) : Sp τ K s m ≤ lev τ K s m :=
  rootSpan_le_labelRaisingSubgroup (phiS τ s) (Nat.cast_nonneg m) (fun _ hα => hα)

theorem rootSpan_ind {S : Set (Fin τ.rank → ℤ)} (P : ModGL τ K → Prop) (h1 : P 1)
    (hmul : ∀ U V, P U → P V → P (U * V)) (hinv : ∀ U, P U → P U⁻¹)
    (hgen : ∀ γ ∈ S, ∀ c : K, P (pinnedX τ K γ c)) : ∀ U ∈ rootSpan τ K S, P U := by
  let H : Subgroup (ModGL τ K) :=
    { carrier := {U | P U}
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      one_mem' := h1
      inv_mem' := fun {a} ha => hinv a ha }
  have : rootSpan τ K S ≤ H := by
    refine iSup₂_le fun γ hγ => ?_
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    exact hgen γ hγ c
  exact fun U hU => this hU

theorem phiS_int (γ : Fin τ.rank → ℤ) : phiS τ s γ = ((s * height γ : ℤ) : ℝ) := by
  rw [phiS_apply]; push_cast; ring

/-- Coordinates: the shift-`m` entries of `U ∈ Sp m` are `c * E_δ`. -/
theorem sp_coord {m : ℕ} (hm : 1 ≤ m) : ∀ U ∈ Sp τ K s m, U ∈ lev τ K s m ∧
    ∀ a b : Label τ, wl τ s a = wl τ s b + m →
      ∃ c : K, ent U a b = c * entE τ K (labelWt τ a - labelWt τ b) a b ∧
        (c ≠ 0 → IsRoot τ (labelWt τ a - labelWt τ b)) := by
  refine rootSpan_ind _ ⟨one_mem _, fun a b hab => ⟨0, by
    simp [ent_one_of_ne (ne_of_wl hm hab)]⟩⟩ ?_ ?_ ?_
  · rintro U V ⟨hU, hU'⟩ ⟨hV, hV'⟩
    refine ⟨mul_mem hU hV, fun a b hab => ?_⟩
    obtain ⟨c1, e1, r1⟩ := hU' a b hab
    obtain ⟨c2, e2, r2⟩ := hV' a b hab
    refine ⟨c1 + c2, by rw [ent_mul hm hU hV hab, e1, e2]; ring, fun hc => ?_⟩
    by_cases h1 : c1 = 0
    · exact r2 (by intro h2; apply hc; rw [h1, h2]; ring)
    · exact r1 h1
  · rintro U ⟨hU, hU'⟩
    refine ⟨inv_mem hU, fun a b hab => ?_⟩
    obtain ⟨c1, e1, r1⟩ := hU' a b hab
    exact ⟨-c1, by rw [ent_inv hm hU hab, e1]; ring, fun hc => r1 (neg_ne_zero.1 hc)⟩
  · rintro γ ⟨hγ, hφ⟩ c
    have hmem := pinnedX_mem_lev (s := s) m hγ hφ c
    refine ⟨hmem, fun a b hab => ?_⟩
    have hne := ne_of_wl hm hab
    rw [phiS_int] at hφ
    have hn : (m : ℤ) ≤ s * height γ := by exact_mod_cast hφ
    rcases hn.eq_or_lt with heq | hlt
    · have hφm : phiS τ s γ = m := by rw [phiS_int, ← heq]; simp
      rw [ent_pinnedX_eq m hm hγ hφm c hab]
      by_cases hE : entE τ K γ a b = 0
      · exact ⟨0, by rw [hE]; ring, fun h => absurd rfl h⟩
      · have hsup := entE_support hγ hE
        have : labelWt τ a - labelWt τ b = γ := by rw [hsup]; abel
        rw [this]
        exact ⟨c, rfl, fun _ => hγ⟩
    · have hgt : ((m + 1 : ℕ) : ℝ) ≤ phiS τ s γ := by
        rw [phiS_int]; push_cast; exact_mod_cast hlt
      have h0 := ent_pinnedX_gt (s := s) m hγ hgt c (by rw [hab]; push_cast; linarith) hne
      exact ⟨0, by rw [h0]; ring, fun h => absurd rfl h⟩


theorem ent_pinnedX_ne {m : ℕ} (hm : 1 ≤ m) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (hφ : (m : ℝ) ≤ phiS τ s γ) (c : K) {a b : Label τ} (hab : wl τ s a = wl τ s b + m)
    (h : ent (pinnedX τ K γ c) a b ≠ 0) : entE τ K γ a b ≠ 0 := by
  have hne := ne_of_wl hm hab
  rw [phiS_int] at hφ
  have hn : (m : ℤ) ≤ s * height γ := by exact_mod_cast hφ
  rcases hn.eq_or_lt with heq | hlt
  · have hφm : phiS τ s γ = m := by rw [phiS_int, ← heq]; simp
    rw [ent_pinnedX_eq m hm hγ hφm c hab] at h
    exact right_ne_zero_of_mul h
  · exfalso
    have hgt : ((m + 1 : ℕ) : ℝ) ≤ phiS τ s γ := by
      rw [phiS_int]; push_cast; exact_mod_cast hlt
    exact h (ent_pinnedX_gt (s := s) m hγ hgt c (by rw [hab]; push_cast; linarith) hne)

/-- The lowering root `α = -s • e_i`. -/
@[expose] def lowRoot (τ : Tag) (s : ℤ) (i : Fin τ.rank) : Fin τ.rank → ℤ :=
  (-s) • (Pi.single i 1 : Fin τ.rank → ℤ)

theorem lowRoot_isRoot (hs : s = 1 ∨ s = -1) (i : Fin τ.rank) : IsRoot τ (lowRoot τ s i) := by
  rcases hs with rfl | rfl
  · simpa [lowRoot] using isRoot_neg_single τ i
  · simpa [lowRoot] using isRoot_single τ i

theorem lowRoot_phi (hs : s = 1 ∨ s = -1) (i : Fin τ.rank) :
    phiS τ s (lowRoot τ s i) = -1 := by
  rcases hs with rfl | rfl <;> simp [lowRoot, phiS_apply, height]

/-- Conjugating a deep root element by the lowering root element. -/
theorem lowConj_gen (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (hs : s = 1 ∨ s = -1)
    (i : Fin τ.rank) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (h2 : (2 : ℝ) ≤ phiS τ s γ)
    (w0 c : K) :
    (IsRoot τ (lowRoot τ s i + γ) ∧
      pinnedX τ K (lowRoot τ s i) w0 * pinnedX τ K γ c * (pinnedX τ K (lowRoot τ s i) w0)⁻¹ =
        pinnedX τ K (lowRoot τ s i + γ) (((commConst τ (lowRoot τ s i) γ (1, 1) : ℤ) : K) * w0 * c)
          * pinnedX τ K γ c ∧
      (commConst τ (lowRoot τ s i) γ (1, 1) = 1 ∨ commConst τ (lowRoot τ s i) γ (1, 1) = -1)) ∨
    (¬ IsRoot τ (lowRoot τ s i + γ) ∧
      pinnedX τ K (lowRoot τ s i) w0 * pinnedX τ K γ c * (pinnedX τ K (lowRoot τ s i) w0)⁻¹ =
        pinnedX τ K γ c) := by
  have hα := lowRoot_isRoot (τ := τ) hs i
  have hαφ := lowRoot_phi (τ := τ) hs i
  have hne : lowRoot τ s i ≠ γ := by
    intro e; rw [e] at hαφ; linarith
  have hne' : lowRoot τ s i ≠ -γ := by
    intro e
    have : phiS τ s γ = 1 := by
      have := congrArg (phiS τ s) e
      rw [hαφ, map_neg] at this; linarith
    linarith
  have key := simply_laced_root_commutator_unit.{0} τ hτ hα hγ hne hne'
  by_cases hr : IsRoot τ (lowRoot τ s i + γ)
  · left
    obtain ⟨hu, hcomm⟩ := (key.1 hr)
    refine ⟨hr, ?_, hu⟩
    have := hcomm K w0 c
    rw [commutatorElement_def] at this
    calc pinnedX τ K (lowRoot τ s i) w0 * pinnedX τ K γ c * (pinnedX τ K (lowRoot τ s i) w0)⁻¹
        = (pinnedX τ K (lowRoot τ s i) w0 * pinnedX τ K γ c * (pinnedX τ K (lowRoot τ s i) w0)⁻¹ *
            (pinnedX τ K γ c)⁻¹) * pinnedX τ K γ c := by group
      _ = _ := by rw [this]
  · right
    refine ⟨hr, ?_⟩
    have hc := key.2 hr K (pinnedX τ K (lowRoot τ s i) w0) (Subgroup.subset_closure ⟨w0, rfl⟩)
      (pinnedX τ K γ c) (Subgroup.subset_closure ⟨c, rfl⟩)
    rw [hc.eq]; group


/-- **Conjugation relation.**  Conjugation by the lowering root element `Y = x_{-s e_i}(w₀)`
sends the shift-`n+1` coordinate of `U ∈ Sp (n+1)` at the root `γ₀` to the shift-`n` coordinate at
`-s e_i + γ₀`, linearly in `w₀`. -/
theorem conj_rel (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (hs : s = 1 ∨ s = -1)
    (i : Fin τ.rank) {n : ℕ} (hn : 1 ≤ n) (w0 : K) {a b a' b' : Label τ}
    {γ0 : Fin τ.rank → ℤ} (hγ0 : IsRoot τ γ0) (hδ : IsRoot τ (lowRoot τ s i + γ0))
    (hab : wl τ s a = wl τ s b + n) (hab' : wl τ s a' = wl τ s b' + (n + 1 : ℕ))
    (ha : labelWt τ a - labelWt τ b = lowRoot τ s i + γ0)
    (ha' : labelWt τ a' - labelWt τ b' = γ0) :
    ∀ U ∈ Sp τ K s (n + 1),
      pinnedX τ K (lowRoot τ s i) w0 * U * (pinnedX τ K (lowRoot τ s i) w0)⁻¹ ∈ lev τ K s n ∧
      ent (pinnedX τ K (lowRoot τ s i) w0 * U * (pinnedX τ K (lowRoot τ s i) w0)⁻¹) a b *
          entE τ K γ0 a' b' =
        w0 * ((commConst τ (lowRoot τ s i) γ0 (1, 1) : ℤ) : K) * ent U a' b' *
          entE τ K (lowRoot τ s i + γ0) a b := by
  set Y := pinnedX τ K (lowRoot τ s i) w0 with hY
  have hαφ := lowRoot_phi (τ := τ) hs i
  have hneab := ne_of_wl hn hab
  have hneab' := ne_of_wl (Nat.succ_le_succ (Nat.zero_le n)) hab'
  have hsup : ∀ {γ : Fin τ.rank → ℤ} {c d : Label τ}, IsRoot τ γ → entE τ K γ c d ≠ 0 →
      labelWt τ c - labelWt τ d = γ := by
    intro γ c d hγ h
    have := entE_support hγ h
    rw [this]; abel
  -- the target is a closure statement
  have hmain : ∀ U ∈ rootSpan τ K {γ | IsRoot τ γ ∧ ((n + 1 : ℕ) : ℝ) ≤ phiS τ s γ},
      U ∈ lev τ K s (n + 1) ∧ Y * U * Y⁻¹ ∈ lev τ K s n ∧
      ent (Y * U * Y⁻¹) a b * entE τ K γ0 a' b' =
        w0 * ((commConst τ (lowRoot τ s i) γ0 (1, 1) : ℤ) : K) * ent U a' b' *
          entE τ K (lowRoot τ s i + γ0) a b := by
    refine rootSpan_ind _ ?_ ?_ ?_ ?_
    · refine ⟨one_mem _, by simpa using one_mem _, ?_⟩
      simp [ent_one_of_ne hneab, ent_one_of_ne hneab']
    · rintro U V ⟨hU1, hU2, hU3⟩ ⟨hV1, hV2, hV3⟩
      refine ⟨mul_mem hU1 hV1, ?_, ?_⟩
      · have : Y * (U * V) * Y⁻¹ = (Y * U * Y⁻¹) * (Y * V * Y⁻¹) := by group
        rw [this]; exact mul_mem hU2 hV2
      · have : Y * (U * V) * Y⁻¹ = (Y * U * Y⁻¹) * (Y * V * Y⁻¹) := by group
        rw [this, ent_mul hn hU2 hV2 hab, ent_mul (Nat.succ_le_succ (Nat.zero_le n)) hU1 hV1 hab']
        linear_combination hU3 + hV3
    · rintro U ⟨hU1, hU2, hU3⟩
      refine ⟨inv_mem hU1, ?_, ?_⟩
      · have : Y * U⁻¹ * Y⁻¹ = (Y * U * Y⁻¹)⁻¹ := by group
        rw [this]; exact inv_mem hU2
      · have : Y * U⁻¹ * Y⁻¹ = (Y * U * Y⁻¹)⁻¹ := by group
        rw [this, ent_inv hn hU2 hab, ent_inv (Nat.succ_le_succ (Nat.zero_le n)) hU1 hab']
        linear_combination -hU3
    · rintro γ ⟨hγ, hφγ⟩ c
      have hx : pinnedX τ K γ c ∈ lev τ K s (n + 1) := pinnedX_mem_lev (n + 1) hγ hφγ c
      have hx' : pinnedX τ K γ c ∈ lev τ K s n := lev_mono (Nat.le_succ n) hx
      have h2 : (2 : ℝ) ≤ phiS τ s γ := le_trans (by exact_mod_cast Nat.succ_le_succ hn) hφγ
      have hxab : ent (pinnedX τ K γ c) a b = 0 :=
        lev_ent_zero hx (by rw [hab]; push_cast; linarith) hneab
      have hRHS0 : γ ≠ γ0 → ent (pinnedX τ K γ c) a' b' = 0 := by
        intro hne
        by_contra hne0
        exact hne (by
          have := hsup hγ (ent_pinnedX_ne (Nat.succ_le_succ (Nat.zero_le n)) hγ hφγ c hab' hne0)
          rw [← this, ha'])
      rcases lowConj_gen hτ hs i hγ h2 w0 c with ⟨hr, hEq, hN⟩ | ⟨hnr, hEq⟩
      · have hφr : phiS τ s (lowRoot τ s i + γ) = phiS τ s γ - 1 := by
          rw [map_add, hαφ]; ring
        have hn' : (n : ℝ) ≤ phiS τ s (lowRoot τ s i + γ) := by
          rw [hφr]; push_cast at hφγ; linarith
        have hmem : pinnedX τ K (lowRoot τ s i + γ)
            (((commConst τ (lowRoot τ s i) γ (1, 1) : ℤ) : K) * w0 * c) ∈ lev τ K s n :=
          pinnedX_mem_lev n hr hn' _
        refine ⟨hx, ?_, ?_⟩
        · rw [hEq]; exact mul_mem hmem hx'
        · rw [hEq, ent_mul hn hmem hx' hab, hxab, add_zero]
          by_cases hγeq : γ = γ0
          · subst hγeq
            have hφ0 : phiS τ s γ = (n + 1 : ℕ) := by
              have := wl_eq_of_labelWt (s := s) trivial (a := a') (b := b') (γ := γ)
                (by rw [← ha']; abel)
              rw [hab'] at this; push_cast at this ⊢; linarith
            have hφδ : phiS τ s (lowRoot τ s i + γ) = n := by
              rw [hφr, hφ0]; push_cast; ring
            rw [ent_pinnedX_eq n hn hr hφδ _ hab, ent_pinnedX_eq (n + 1) (Nat.succ_le_succ
              (Nat.zero_le n)) hγ hφ0 c hab']
            ring
          · have hz : ent (pinnedX τ K (lowRoot τ s i + γ)
                (((commConst τ (lowRoot τ s i) γ (1, 1) : ℤ) : K) * w0 * c)) a b = 0 := by
              by_contra hne0
              apply hγeq
              have := hsup hr (ent_pinnedX_ne hn hr hn' _ hab hne0)
              rw [ha] at this
              exact add_left_cancel this.symm
            rw [hz, hRHS0 hγeq]; ring
      · refine ⟨hx, by rw [hEq]; exact hx', ?_⟩
        rw [hEq, hxab]
        have hγne : γ ≠ γ0 := by
          rintro rfl; exact hnr hδ
        rw [hRHS0 hγne]; ring
  intro U hU
  obtain ⟨h1, h2, h3⟩ := hmain U hU
  exact ⟨h2, h3⟩


/-- Product of root elements along a list. -/
@[expose] def prodE (τ : Tag) (K : Type) [Field K] (l : List (Fin τ.rank → ℤ))
    (c : (Fin τ.rank → ℤ) → K) : ModGL τ K :=
  (l.map fun α => pinnedX τ K α (c α)).prod

theorem prodE_filter (p : (Fin τ.rank → ℤ) → Prop) [DecidablePred p] (c : (Fin τ.rank → ℤ) → K)
    (l : List (Fin τ.rank → ℤ)) (h : ∀ α ∈ l, ¬ p α → c α = 0) :
    prodE τ K l c = prodE τ K (l.filter fun α => decide (p α)) c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun α hα => h α (List.mem_cons_of_mem _ hα))
    by_cases hp : p a
    · simp [prodE, List.filter_cons, hp] at ih' ⊢
      exact ih'
    · have := h a (List.mem_cons_self ..) hp
      simp [prodE, List.filter_cons, hp, this, pinnedX_zero] at ih' ⊢
      exact ih'

theorem prodE_mem_lev (m : ℕ) (l : List (Fin τ.rank → ℤ))
    (hl : ∀ α ∈ l, IsRoot τ α ∧ (m : ℝ) ≤ phiS τ s α) (c : (Fin τ.rank → ℤ) → K) :
    prodE τ K l c ∈ lev τ K s m := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    exact mul_mem (pinnedX_mem_lev m (hl a (List.mem_cons_self ..)).1
      (hl a (List.mem_cons_self ..)).2 _) (ih fun α hα => hl α (List.mem_cons_of_mem _ hα))

theorem prodE_mem_Sp (m : ℕ) (l : List (Fin τ.rank → ℤ))
    (hl : ∀ α ∈ l, IsRoot τ α ∧ (m : ℝ) ≤ phiS τ s α) (c : (Fin τ.rank → ℤ) → K) :
    prodE τ K l c ∈ Sp τ K s m := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    refine mul_mem ?_ (ih fun α hα => hl α (List.mem_cons_of_mem _ hα))
    exact Subgroup.mem_iSup_of_mem a (Subgroup.mem_iSup_of_mem (hl a (List.mem_cons_self ..))
      (Subgroup.subset_closure ⟨_, rfl⟩))

/-- Shift-`m` entries of a list product of root elements of level `≥ m`. -/
theorem ent_prodE {m : ℕ} (hm : 1 ≤ m) (l : List (Fin τ.rank → ℤ)) (hnd : l.Nodup)
    (hl : ∀ α ∈ l, IsRoot τ α ∧ (m : ℝ) ≤ phiS τ s α) (c : (Fin τ.rank → ℤ) → K)
    {a b : Label τ} (hab : wl τ s a = wl τ s b + m) :
    ent (prodE τ K l c) a b =
      (if labelWt τ a - labelWt τ b ∈ l then c (labelWt τ a - labelWt τ b) else 0) *
        entE τ K (labelWt τ a - labelWt τ b) a b := by
  induction l with
  | nil => simp [prodE, ent_one_of_ne (ne_of_wl hm hab)]
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    have hl' : ∀ α ∈ l, IsRoot τ α ∧ (m : ℝ) ≤ phiS τ s α := fun α hα =>
      hl α (List.mem_cons_of_mem _ hα)
    have hnd' := List.nodup_cons.1 hnd
    have ih' := ih hnd'.2 hl'
    have hmem1 : pinnedX τ K x (c x) ∈ lev τ K s m := pinnedX_mem_lev m hx.1 hx.2 _
    have hmem2 : prodE τ K l c ∈ lev τ K s m := prodE_mem_lev m l hl' c
    have hprod : prodE τ K (x :: l) c = pinnedX τ K x (c x) * prodE τ K l c := by
      simp [prodE]
    rw [hprod, ent_mul hm hmem1 hmem2 hab, ih']
    set δ := labelWt τ a - labelWt τ b with hδ
    by_cases hxδ : x = δ
    · have hφ : phiS τ s x = m := by
        have := wl_eq_of_labelWt (s := s) trivial (a := a) (b := b) (γ := x)
          (by rw [hxδ, hδ]; abel)
        rw [hab] at this; linarith
      rw [ent_pinnedX_eq m hm hx.1 hφ _ hab, ← hxδ]
      have : x ∉ l := hnd'.1
      simp [this]
    · have h0 : ent (pinnedX τ K x (c x)) a b = 0 := by
        by_contra hne
        exact hxδ (by
          have := entE_support hx.1 (ent_pinnedX_ne hm hx.1 hx.2 _ hab hne)
          rw [hδ, this]; abel)
      rw [h0, zero_add]
      have : δ ∈ x :: l ↔ δ ∈ l := by
        constructor
        · intro h
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hxδ
          · exact h
        · exact fun h => List.mem_cons_of_mem _ h
      simp only [this]

end CFSG.LeanEval.Ore.ExcResidue
