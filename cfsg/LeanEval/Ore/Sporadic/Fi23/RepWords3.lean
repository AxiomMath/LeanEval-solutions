module

public import LeanEval.Ore.Sporadic.Fi23.RepWords2
public import LeanEval.Ore.Sporadic.Fi23.PairNT

/-!
# Fi23: S4, class data (non-conjugacy and centraliser bounds) for the explicit representatives `wordJ ∘ Wa`

The properties of the frozen representatives `repJ` follow from the explicit lemmas of `ClassData.lean`
(`no_transporter_of_pairAt`, `cent_card_le`, `tauK_*`); they transfer to `wordJ (Wa a)` by conjugacy.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 Asm Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Each class representative `tauJ k` is non-trivial. -/
theorem tauJ_ne (k : Fin 97) : tauJ k ≠ 1 := by
  intro h
  apply tauK_ne k
  rw [← ρ_tauJ, h, map_one]

/-- Given the pair certificates, distinct class representatives are not conjugate in `J`. -/
theorem tauJ_nonconj (hpair : ∀ j k : Fin 97, j < k → PairAt j k) :
    ∀ j k : Fin 97, j ≠ k → ¬ IsConj (tauJ j) (tauJ k) := by
  have key : ∀ j k : Fin 97, j < k → ¬ IsConj (tauJ j) (tauJ k) := by
    intro j k hjk hc
    obtain ⟨c, hc'⟩ := isConj_iff.1 hc
    refine no_transporter_of_pairAt (hpair j k hjk) ⟨ρ c, ρ_mem_Gp c, ?_⟩
    have h2 := congrArg ρ hc'
    rw [map_mul, map_mul, map_inv, ρ_tauJ, ρ_tauJ] at h2
    calc ρ c * tauK j = (ρ c * tauK j * (ρ c)⁻¹) * ρ c := by group
      _ = tauK k * ρ c := by rw [h2]
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact fun hc => key k j h hc.symm

/-- Given the class-scan certificates, the centraliser of `tauJ k` in `J` has order at most the class-data product `Nprod (A k) 0 6`. -/
theorem tauJ_cent (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, ∀ i < 6, HclsAt A k i) (k : Fin 97) :
    Nat.card (Subgroup.centralizer ({tauJ k} : Set J)) ≤ Nprod (A k) 0 6 := by
  have key : Nat.card (Subgroup.centralizer ({tauJ k} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({(⟨tauK k, tauK_mem k⟩ : Gp)} : Set Gp)) := by
    refine Nat.card_le_card_of_injective
      (fun c => (⟨⟨ρ c.1, ρ_mem_Gp c.1⟩, ?_⟩ : Subgroup.centralizer ({(⟨tauK k, tauK_mem k⟩ : Gp)} : Set Gp))) ?_
    · intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have := Subgroup.mem_centralizer_iff.1 c.2 (tauJ k) (by simp)
      have h2 := congrArg ρ this
      rw [map_mul, map_mul, ρ_tauJ] at h2
      exact Subtype.ext h2
    · intro a b hab
      exact Subtype.ext (ρ_injective (congrArg (fun z => (z.1 : Perm (Fin 31671))) hab))
  exact key.trans (cent_card_le (tauK_mem k) (tauK_setup_diag k) (A k) (hcls k))

/-- class data for the explicit frozen representatives `repJ` -/
theorem repJ_classData (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, ∀ i < 6, HclsAt A k i)
    (hpair : ∀ j k : Fin 97, j < k → PairAt j k) (hm : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (sigma k) 1) :
    (∀ a b, a ≠ b → ¬ IsConj (repJ a) (repJ b)) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({repJ j} : Set J)) ≤ atlasCent.getD j 1 := by
  refine ⟨?_, ?_⟩
  · intro a b hab hconj
    by_cases ha : a = 0
    · subst ha
      obtain ⟨kb, rfl⟩ := sigma_surj b (fun hb => hab hb.symm)
      rw [repJ_zero, repJ_sigma] at hconj
      exact tauJ_ne kb (isConj_one_right.1 hconj)
    · obtain ⟨ka, rfl⟩ := sigma_surj a ha
      by_cases hb : b = 0
      · subst hb
        rw [repJ_zero, repJ_sigma] at hconj
        exact tauJ_ne ka (isConj_one_left.1 hconj)
      · obtain ⟨kb, rfl⟩ := sigma_surj b hb
        rw [repJ_sigma, repJ_sigma] at hconj
        exact tauJ_nonconj hpair ka kb (fun h => hab (by rw [h])) hconj
  · intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : atlasCent.getD ((0 : Fin 98) : ℕ) 1 = 4089470473293004800 := atlas_id
      rw [repJ_zero, h0, ← card_J]
      have : Subgroup.centralizer ({(1 : J)} : Set J) = ⊤ := by
        simp [Subgroup.centralizer_eq_top_iff_subset]
      rw [this]
      simp
    · obtain ⟨k, rfl⟩ := sigma_surj j hj
      rw [repJ_sigma, ← hm k]
      exact tauJ_cent A hcls k

/-- `tauJ_nonconj` from the pair certificates `PairAtNT` -/
theorem tauJ_nonconj_nt (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k) :
    ∀ j k : Fin 97, j ≠ k → ¬ IsConj (tauJ j) (tauJ k) := by
  have key : ∀ j k : Fin 97, j < k → ¬ IsConj (tauJ j) (tauJ k) := by
    intro j k hjk hc
    obtain ⟨c, hc'⟩ := isConj_iff.1 hc
    refine no_transporter_of_pairAtNT (hpair j k hjk) ⟨ρ c, ρ_mem_Gp c, ?_⟩
    have h2 := congrArg ρ hc'
    rw [map_mul, map_mul, map_inv, ρ_tauJ, ρ_tauJ] at h2
    calc ρ c * tauK j = (ρ c * tauK j * (ρ c)⁻¹) * ρ c := by group
      _ = tauK k * ρ c := by rw [h2]
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact fun hc => key k j h hc.symm

/-- `tauJ_cent` with the disjunctive class certificate `HclsOr` -/
theorem tauJ_cent_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k) (k : Fin 97) :
    Nat.card (Subgroup.centralizer ({tauJ k} : Set J)) ≤ Nprod (A k) 0 6 := by
  have key : Nat.card (Subgroup.centralizer ({tauJ k} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({(⟨tauK k, tauK_mem k⟩ : Gp)} : Set Gp)) := by
    refine Nat.card_le_card_of_injective
      (fun c => (⟨⟨ρ c.1, ρ_mem_Gp c.1⟩, ?_⟩ : Subgroup.centralizer ({(⟨tauK k, tauK_mem k⟩ : Gp)} : Set Gp))) ?_
    · intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have := Subgroup.mem_centralizer_iff.1 c.2 (tauJ k) (by simp)
      have h2 := congrArg ρ this
      rw [map_mul, map_mul, ρ_tauJ] at h2
      exact Subtype.ext h2
    · intro a b hab
      exact Subtype.ext (ρ_injective (congrArg (fun z => (z.1 : Perm (Fin 31671))) hab))
  exact key.trans ((hcls k).elim (cent_card_le (tauK_mem k) (tauK_setup_diag k) (A k)) id)

/-- `repJ_classData` from `HclsOr` and `PairAtNT` -/
theorem repJ_classData_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k)
    (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k) (hm : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (sigma k) 1) :
    (∀ a b, a ≠ b → ¬ IsConj (repJ a) (repJ b)) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({repJ j} : Set J)) ≤ atlasCent.getD j 1 := by
  refine ⟨?_, ?_⟩
  · intro a b hab hconj
    by_cases ha : a = 0
    · subst ha
      obtain ⟨kb, rfl⟩ := sigma_surj b (fun hb => hab hb.symm)
      rw [repJ_zero, repJ_sigma] at hconj
      exact tauJ_ne kb (isConj_one_right.1 hconj)
    · obtain ⟨ka, rfl⟩ := sigma_surj a ha
      by_cases hb : b = 0
      · subst hb
        rw [repJ_zero, repJ_sigma] at hconj
        exact tauJ_ne ka (isConj_one_left.1 hconj)
      · obtain ⟨kb, rfl⟩ := sigma_surj b hb
        rw [repJ_sigma, repJ_sigma] at hconj
        exact tauJ_nonconj_nt hpair ka kb (fun h => hab (by rw [h])) hconj
  · intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : atlasCent.getD ((0 : Fin 98) : ℕ) 1 = 4089470473293004800 := atlas_id
      rw [repJ_zero, h0, ← card_J]
      have : Subgroup.centralizer ({(1 : J)} : Set J) = ⊤ := by
        simp [Subgroup.centralizer_eq_top_iff_subset]
      rw [this]
      simp
    · obtain ⟨k, rfl⟩ := sigma_surj j hj
      rw [repJ_sigma, ← hm k]
      exact tauJ_cent_nt A hcls k

end CFSG.LeanEval.Ore.Fi23S
