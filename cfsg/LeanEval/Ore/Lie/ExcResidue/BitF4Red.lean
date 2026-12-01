module

public import LeanEval.Ore.Lie.ExcResidue.BitBase
public import CFSG.LieType.Chevalley.RootCommutator

/-!
# F4(3) bit lemma: conjugation by a lowering root element and the layer reduction

`conj_Sp_le`: `y_i(w) Sp(n) y_i(w)⁻¹ ≤ Sp(max (n-2) 1)` (general `τ` from a root-system hypothesis
`ConjBound τ`, proved for `F4`), via the general root commutator formula.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K]

/-- Root-system input: roots `p·(-e_i) + q·γ` (`p, q ≥ 1`) of a root `γ` of height `≥ 2` have
height `≥ max (ht γ - 2) 1`. -/
@[expose] def ConjBound (τ : Tag) : Prop :=
  ∀ (i : Fin τ.rank) (γ : Fin τ.rank → ℤ), IsRoot τ γ → 2 ≤ height γ → ∀ p q : ℕ, 0 < p → 0 < q →
    IsRoot τ (p • (-(Pi.single i 1 : Fin τ.rank → ℤ)) + q • γ) →
    max (height γ - 2) 1 ≤ height (p • (-(Pi.single i 1 : Fin τ.rank → ℤ)) + q • γ)

theorem F4_coord_bound : ∀ δ ∈ rootFinset Tag.F4, ∀ j, δ j ≤ 4 ∧ -4 ≤ δ j := by
  decide +kernel

theorem F4_conj_check : ∀ i : Fin Tag.F4.rank, ∀ γ ∈ rootFinset Tag.F4, 2 ≤ height γ →
    ∀ p ∈ Finset.range 21, ∀ q ∈ Finset.range 5, 0 < p → 0 < q →
    (p • (-(Pi.single i 1 : Fin Tag.F4.rank → ℤ)) + q • γ) ∈ rootFinset Tag.F4 →
    max (height γ - 2) 1 ≤ height (p • (-(Pi.single i 1 : Fin Tag.F4.rank → ℤ)) + q • γ) := by
  decide +kernel

theorem ConjBound_F4 : ConjBound Tag.F4 := by
  intro i γ hγ h2 p q hp hq hδ
  -- `γ` has a positive coordinate off `i`
  have hnn : ∀ j, 0 ≤ γ j := by
    rcases hγ.nonneg_or_nonpos with h | h
    · exact h
    · exfalso
      have : height γ ≤ 0 := Finset.sum_nonpos fun j _ => h j
      omega
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < γ j := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ j, j ≠ i → γ j = 0 := fun j hj => le_antisymm (hcon j hj) (hnn j)
    have hg : γ = γ i • (Pi.single i 1 : Fin Tag.F4.rank → ℤ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hall k hk, Pi.single_apply, hk]
    have hr : IsRoot Tag.F4 (γ i • (Pi.single i 1 : Fin Tag.F4.rank → ℤ)) := hg ▸ hγ
    rcases (isRoot_smul_single_iff i (γ i)).1 hr with h | h
    · have : height γ = 1 := by rw [hg, h]; simp [height]
      omega
    · have : height γ = -1 := by rw [hg, h]; simp [height]
      omega
  have hδ' : p • (-(Pi.single i 1 : Fin Tag.F4.rank → ℤ)) + q • γ ∈ rootFinset Tag.F4 :=
    mem_rootFinset.2 hδ
  have hb := F4_coord_bound _ hδ'
  have hqj : (q : ℤ) ≤ 4 := by
    have := (hb j).1
    simp [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, hji] at this
    nlinarith
  have hpi : (p : ℤ) ≤ 20 := by
    have h1 := (hb i).2
    have h2 := (hb i).1
    have hgi : γ i ≤ 4 := (F4_coord_bound γ (mem_rootFinset.2 hγ) i).1
    simp [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply] at h1
    nlinarith [hnn i]
  exact F4_conj_check i γ (mem_rootFinset.2 hγ) h2 p (Finset.mem_range.2 (by omega)) q
    (Finset.mem_range.2 (by omega)) hp hq hδ'


theorem phiS_one_le_iff (m : ℕ) (γ : Fin τ.rank → ℤ) : ((m : ℕ) : ℝ) ≤ phiS τ 1 γ ↔ (m : ℤ) ≤ height γ := by
  rw [phiS_one]; exact_mod_cast Iff.rfl

/-- Conjugation by a lowering simple root element lowers the level by at most two (staying `≥ 1`). -/
theorem conj_Sp_le (hB : ConjBound τ) (i : Fin τ.rank) (w : K) {n : ℕ} (hn : 2 ≤ n) :
    ∀ U ∈ Sp τ K 1 n, yUnit τ K i w * U * (yUnit τ K i w)⁻¹ ∈ Sp τ K 1 (max (n - 2) 1) := by
  intro U hU
  set Y := yUnit τ K i w with hY
  have hrootα : IsRoot τ (-(Pi.single i 1 : Fin τ.rank → ℤ)) := isRoot_neg_single τ i
  refine rootSpan_ind (S := {γ | IsRoot τ γ ∧ (n : ℝ) ≤ phiS τ 1 γ})
    (fun U => Y * U * Y⁻¹ ∈ Sp τ K 1 (max (n - 2) 1)) (by simpa using one_mem _) ?_ ?_ ?_ U hU
  · intro U V hU hV
    have : Y * (U * V) * Y⁻¹ = (Y * U * Y⁻¹) * (Y * V * Y⁻¹) := by group
    rw [this]; exact mul_mem hU hV
  · intro U hU
    have : Y * U⁻¹ * Y⁻¹ = (Y * U * Y⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hU
  · rintro γ ⟨hγ, hφ⟩ c
    have hh : (n : ℤ) ≤ height γ := (phiS_one_le_iff n γ).1 hφ
    have h2 : 2 ≤ height γ := by omega
    have hne1 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ γ := by
      intro e
      have := congrArg height e
      have h1 : height (-(Pi.single i 1 : Fin τ.rank → ℤ)) = -1 := by simp [height]
      omega
    have hne2 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ -γ := by
      intro e
      have := congrArg height e
      have h1 : height (-(Pi.single i 1 : Fin τ.rank → ℤ)) = -1 := by simp [height]
      have h3 : height (-γ) = - height γ := by simp [height]
      omega
    obtain ⟨-, hmem, -, -, hF⟩ := root_commutator_formula.{0} τ hrootα hγ hne1 hne2
    have hx : pinnedX τ K γ c ∈ Sp τ K 1 (max (n - 2) 1) :=
      Sp_mono (by omega) (Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem ⟨hγ, hφ⟩
        (Subgroup.subset_closure ⟨c, rfl⟩)))
    have hYe : Y = pinnedX τ K (-(Pi.single i 1 : Fin τ.rank → ℤ)) w := by
      rw [hY, pinnedX_neg_single]
    have key := hF K w c
    rw [← pinnedX_neg, ← pinnedX_neg] at key
    have e1 : Y * pinnedX τ K γ c * Y⁻¹ =
        (((commPairs τ (-(Pi.single i 1 : Fin τ.rank → ℤ)) γ).map fun p =>
          pinnedX τ K (p.1 • (-(Pi.single i 1 : Fin τ.rank → ℤ)) + p.2 • γ)
            ((commConst τ (-(Pi.single i 1 : Fin τ.rank → ℤ)) γ p : K) * w ^ p.1 * c ^ p.2)).prod) *
          pinnedX τ K γ c := by
      rw [← key, hYe, pinnedX_neg]; group
    show Y * pinnedX τ K γ c * Y⁻¹ ∈ _
    rw [e1]
    refine mul_mem (Subgroup.list_prod_mem _ ?_) hx
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨hp1, hp2, hpr⟩ := (hmem p).1 hp
    have hbd := hB i γ hγ h2 p.1 p.2 hp1 hp2 hpr
    refine Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem
      (show (p.1 • (-(Pi.single i 1 : Fin τ.rank → ℤ)) + p.2 • γ) ∈
        {γ | IsRoot τ γ ∧ (((max (n - 2) 1 : ℕ) : ℕ) : ℝ) ≤ phiS τ 1 γ} from
        ⟨hpr, (phiS_one_le_iff _ _).2 (by
          have : ((max (n - 2) 1 : ℕ) : ℤ) = max ((n : ℤ) - 2) 1 := by omega
          rw [this]; omega)⟩)
      (Subgroup.subset_closure ⟨_, rfl⟩))

/-- The descent hypothesis (supplied by the kernel table for `F4`, `|K| = 3`). -/
@[expose] def ClaimC (τ : Tag) (K : Type) [Field K] : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ U ∈ Sp τ K 1 m, (∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m ∧ ent U a b ≠ 0) →
    ∃ (i : Fin τ.rank) (w : K), ∃ a b : Label τ, a ≠ b ∧ wl τ 1 a < wl τ 1 b + m ∧
      ent (yUnit τ K i w * U * (yUnit τ K i w)⁻¹) a b ≠ 0

/-- Minimal level of an element of `Sp 1`. -/
theorem exists_level_of_Sp1 {U : ModGL τ K} (hU : U ∈ Sp τ K 1 1) {m : ℕ}
    (hw : ∃ a b : Label τ, a ≠ b ∧ wl τ 1 a < wl τ 1 b + m ∧ ent U a b ≠ 0) :
    ∃ m' : ℕ, 1 ≤ m' ∧ m' < m ∧ U ∈ Sp τ K 1 m' ∧
      ∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m' ∧ ent U a b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ m → U ∈ Sp τ K 1 k := by
    intro k hk1 hkm
    induction k, hk1 using Nat.le_induction with
    | base => exact hU
    | succ k hk ih =>
      have ihk := ih (by omega)
      have hnowit : ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + k → ent U a b = 0 := by
        intro a b hab
        exact hcon k hk (by omega) ihk a b hab
      exact sp_succ hk ihk (labelRaises_succ_of_nowit hk (Sp_le_lev k ihk) hnowit)
  obtain ⟨a, b, hab, hlt, hne⟩ := hw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · push_cast at hlt
    exact hne (lev_ent_zero (Sp_le_lev 1 hU) (by push_cast; linarith) hab)
  · exact hne (lev_ent_zero (Sp_le_lev m (hall m hm le_rfl)) hlt hab)

/-- **Descent** (given the kernel table `ClaimC`): a nontrivial level-`m` element has a
negative-unipotent conjugate in `U⁺` with a pivot. -/
theorem descent_gen (hB : ConjBound τ) (hC : ClaimC τ K)
    (hL1 : ∀ U ∈ Sp τ K 1 1, ∀ a b : Label τ, wl τ 1 a = wl τ 1 b + ((1 : ℕ) : ℝ) →
      ent U a b ≠ 0 → ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j U b') :
    ∀ m : ℕ, 1 ≤ m → ∀ U ∈ Sp τ K 1 m,
      (∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m ∧ ent U a b ≠ 0) →
      ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
        ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm U hU hw
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨a, b, hab, hne⟩ := hw
    obtain ⟨j, b', hb', hC'⟩ := hL1 U hU a b (by simpa using hab) hne
    exact ⟨1, one_mem _, by simpa using Sp_one_le_pos hU, j, b', hb', by simpa using hC'⟩
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨i, w, a, b, hab, hlt, hne⟩ := hC m hm2 U hU hw
    set Y := yUnit τ K i w with hY
    have hU' : Y * U * Y⁻¹ ∈ Sp τ K 1 1 :=
      Sp_mono (by omega) (conj_Sp_le hB i w hm2 U hU)
    obtain ⟨m', hm'1, hm'm, hUm', hw'⟩ := exists_level_of_Sp1 hU' ⟨a, b, hab, hlt, hne⟩
    obtain ⟨Z, hZ, hZpos, j, b', hb', hCo⟩ := ih m' hm'm hm'1 _ hUm' hw'
    refine ⟨Z * Y, mul_mem hZ (yUnit_mem_neg i w), ?_, j, b', hb', ?_⟩
    · simpa [mul_assoc] using hZpos
    · simpa [mul_assoc] using hCo

/-- Base of pivot existence from the descent. -/
theorem exists_pivot_of_Sp_gen
    (hdesc : ∀ m : ℕ, 1 ≤ m → ∀ U ∈ Sp τ K 1 m,
      (∃ a b : Label τ, wl τ 1 a = wl τ 1 b + m ∧ ent U a b ≠ 0) →
      ∃ Z ∈ negUnipotent τ K, Z * U * Z⁻¹ ∈ posUnipotent τ K ∧
        ∃ (j : Fin τ.rank) (b' : K), b' ≠ 0 ∧ Coord τ K j (Z * U * Z⁻¹) b')
    {U : ModGL τ K}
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
        fun hw => hno (hdesc m (by omega) U ih hw)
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

end CFSG.LeanEval.Ore.ExcResidue
