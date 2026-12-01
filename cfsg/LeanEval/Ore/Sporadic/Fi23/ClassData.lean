module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm

/-!
# Fi23 assembly: the class data of the 97 non-identity classes (for the Fi24' fusion route)

From the assembly inputs (`A`, `HclsAt`, `PairAt`) we get, in the permutation model `Gp` (and transferred to the
matrix group `J` by `JequivGp`), 97 pairwise non-conjugate non-identity elements `τ k` with
`|C(τ k)| ≤ Nprod (A k) 0 6`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 Wit

/-- the class representative `k` as a permutation of the 31671 points -/
@[expose] def tauK (k : Fin 97) : P 31671 := Fi23Tab.fast.path.perm (cs k)

theorem tauK_mem (k : Fin 97) : tauK k ∈ Gp := Fi23Tab.fast.path.perm_mem _ (hvc k)

theorem tauK_ne (k : Fin 97) : tauK k ≠ 1 := by
  obtain ⟨p, hp, hne'⟩ := hne k
  intro h
  apply hne'
  rw [Fi23Tab.fast.path.ev_eq _ (hvc k) p hp]
  exact (congrArg (fun z => app z p) h).trans (app_one p)

theorem orderOf_tauK (k : Fin 97) : orderOf (tauK k) = ordv k :=
  Fi23Tab.fast.orderOf_cert (hvc k) (hord k).1 (hord k).2.1 (hord k).2.2

theorem tauK_setup (j k : Fin 97) :
    Setup Gp (tauK j) (tauK k) (cfgP j k) :=
  Fi23Tab.fast.setupF ordP FXsP [] (frc j) (hvc j) (hvc k) (hfrc j) (hFX0 j k)

theorem tauK_setup_diag (k : Fin 97) : Setup Gp (tauK k) (tauK k) (cfgK k) :=
  Fi23Tab.fast.setupF ordP FXsP [] (frc k) (hvc k) (hvc k) (hfrc k) (hFX0 k k)

theorem no_transporter_of_pairAt {j k : Fin 97} (h : PairAt j k) : ¬ ∃ y ∈ Gp, y * tauK j = tauK k * y := by
  rcases h with h | ⟨e, c, h⟩ | h
  · exact no_transporter_of_order_ne (by rw [orderOf_tauK, orderOf_tauK]; exact h) Gp
  · refine no_transporter_of_count_ne Fi23Tab.fast.lab_inv e c ?_
    unfold tauK
    rw [← Fi23Tab.fast.cntF_eq (hvc j), ← Fi23Tab.fast.cntF_eq (hvc k)]
    exact h
  · exact no_transporter (tauK_setup j k) h

/-- **Class data in the permutation model.** -/
theorem gp_classData (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, ∀ i < 6, HclsAt A k i)
    (hpair : ∀ j k : Fin 97, j < k → PairAt j k) :
    ∃ τ : Fin 97 → Gp, (∀ k, τ k ≠ 1) ∧ (∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) ∧
      ∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) ≤ Nprod (A k) 0 6 := by
  refine ⟨fun k => ⟨tauK k, tauK_mem k⟩, fun k h => tauK_ne k (congrArg Subtype.val h), ?_, fun k => ?_⟩
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj_of_no_transporter (tauK_mem j) (tauK_mem k)
        (no_transporter_of_pairAt (hpair j k h))
    · intro hc
      exact not_conj_of_no_transporter (tauK_mem k) (tauK_mem j)
        (no_transporter_of_pairAt (hpair k j h)) hc.symm
  · exact cent_card_le (tauK_mem k) (tauK_setup_diag k) (A k) (hcls k)

/-- ATLAS/CTblLib centraliser orders of the 98 classes of Fi23 (class order of `Fi24D/Table.lean`), identity first -/
@[expose] def atlasCent : List ℕ := [4089470473293004800, 129123503308800, 73574645760, 318504960, 13756055040, 1632586752, 37791360, 944784, 5806080, 331776, 92160, 36864, 25200, 39191040, 5038848, 622080, 373248, 279936, 248832, 155520, 62208, 41472, 34992, 15552, 10368, 5184, 3888, 1296, 840, 384, 384, 384, 17496, 5832, 5832, 1458, 162, 1200, 240, 240, 44, 8640, 3456, 3456, 2592, 2592, 1152, 1152, 864, 576, 432, 288, 288, 216, 144, 72, 78, 78, 84, 56, 360, 90, 32, 32, 17, 648, 324, 216, 216, 216, 216, 54, 54, 120, 40, 42, 44, 44, 44, 23, 23, 48, 48, 48, 26, 26, 27, 28, 120, 60, 30, 35, 36, 36, 39, 39, 42, 60]

/-- the combinatorial core of the class-data statement, for an arbitrary finite group -/
theorem classData_abstract {G : Type*} [Group G] [Finite G] (N : ℕ) (hN : Nat.card G = N)
    (cent : Fin 98 → ℕ) (hid : cent 0 = N) (t : Fin 97 → G) (σ : Fin 97 → Fin 98)
    (hσ : Function.Injective σ) (h0 : ∀ k, σ k ≠ 0) (hne1 : ∀ k, t k ≠ 1)
    (hnc : ∀ j k, j ≠ k → ¬ IsConj (t j) (t k))
    (hcent : ∀ k, Nat.card (Subgroup.centralizer ({t k} : Set G)) ≤ cent (σ k)) :
    ∃ r : Fin 98 → G, (∀ a b, a ≠ b → ¬ IsConj (r a) (r b)) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({r j} : Set G)) ≤ cent j := by
  classical
  have hsurj : ∀ j : Fin 98, j ≠ 0 → ∃ k, σ k = j := by
    have hsub : Finset.image σ Finset.univ ⊆ Finset.univ.erase (0 : Fin 98) := by
      intro j hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
      simp [h0 k]
    have hcard : (Finset.image σ Finset.univ).card = (Finset.univ.erase (0 : Fin 98)).card := by
      rw [Finset.card_image_of_injective _ hσ]; simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    intro j hj
    have : j ∈ Finset.image σ Finset.univ := by rw [hEq]; simp [hj]
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 this
    exact ⟨k, hk⟩
  let r : Fin 98 → G := fun j => if h : ∃ k, σ k = j then t h.choose else 1
  have hr : ∀ k, r (σ k) = t k := by
    intro k
    have h : ∃ k', σ k' = σ k := ⟨k, rfl⟩
    simp only [r, dif_pos h]
    rw [hσ h.choose_spec]
  have hr0 : r 0 = 1 := by
    have h : ¬ ∃ k, σ k = 0 := fun ⟨k, hk⟩ => h0 k hk
    simp only [r, dif_neg h]
  refine ⟨r, ?_, ?_⟩
  · intro a b hab hconj
    by_cases ha : a = 0
    · subst ha
      obtain ⟨kb, rfl⟩ := hsurj b (fun hb => hab hb.symm)
      rw [hr0, hr] at hconj
      exact hne1 kb (isConj_one_right.1 hconj)
    · obtain ⟨ka, rfl⟩ := hsurj a ha
      by_cases hb : b = 0
      · subst hb
        rw [hr0, hr] at hconj
        exact hne1 ka (isConj_one_left.1 hconj)
      · obtain ⟨kb, rfl⟩ := hsurj b hb
        rw [hr, hr] at hconj
        exact hnc ka kb (fun h => hab (by rw [h])) hconj
  · intro j
    by_cases hj : j = 0
    · subst hj
      rw [hr0, hid, ← hN]
      have : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
        simp [Subgroup.centralizer_eq_top_iff_subset]
      rw [this]
      simp
    · obtain ⟨k, rfl⟩ := hsurj j hj
      rw [hr]; exact hcent k

/-- **Class data for the Fi24' fusion route** (the `fi23_class_data` of Fi24-D with the ATLAS centraliser
orders), from the assembly inputs and a matching `σ` of the 97 non-identity classes to the ATLAS list. -/
theorem classData_J (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, ∀ i < 6, HclsAt A k i)
    (hpair : ∀ j k : Fin 97, j < k → PairAt j k)
    (σ : Fin 97 → Fin 98) (hσ : Function.Injective σ) (h0 : ∀ k, σ k ≠ 0)
    (hm : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (σ k) 1)
    (hid : atlasCent.getD 0 1 = 4089470473293004800) :
    ∃ r : Fin 98 → J, (∀ a b, a ≠ b → ¬ IsConj (r a) (r b)) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({r j} : Set J)) ≤ atlasCent.getD j 1 := by
  obtain ⟨τ, hne1, hnc, hcent⟩ := gp_classData A hcls hpair
  refine classData_abstract (G := J) 4089470473293004800 card_J (fun j => atlasCent.getD j 1) hid
    (fun k => JequivGp.symm (τ k)) σ hσ h0 (fun k h => hne1 k (by simpa using h)) ?_ ?_
  · intro a b hab hc
    obtain ⟨c, hc'⟩ := isConj_iff.1 hc
    refine hnc a b hab (isConj_iff.2 ⟨JequivGp c, ?_⟩)
    have h2 := congrArg JequivGp hc'
    simpa [map_mul, map_inv] using h2
  · intro k
    have key : Nat.card (Subgroup.centralizer ({JequivGp.symm (τ k)} : Set J)) ≤
        Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) := by
      refine Nat.card_le_card_of_injective
        (fun c => (⟨JequivGp c.1, ?_⟩ : Subgroup.centralizer ({τ k} : Set Gp))) ?_
      · intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        have := Subgroup.mem_centralizer_iff.1 c.2 (JequivGp.symm (τ k)) (by simp)
        have h2 := congrArg JequivGp this
        simpa [map_mul] using h2
      · intro a b hab
        exact Subtype.ext (JequivGp.injective (congrArg Subtype.val hab))
    have h2 := hm k
    have h3 := hcent k
    show _ ≤ atlasCent.getD (σ k) 1
    omega

end CFSG.LeanEval.Ore.Fi23S.Asm
