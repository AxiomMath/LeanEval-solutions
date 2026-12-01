module

public import LeanEval.Ore.Sporadic.Fi24Big.Tables

/-!
# Fi24' × CertKitBig: the level-1 tree is the orbit `orbOne`

The tree at level 1 (letters fixing the base point `0`) has `275264` nodes, and the corpus knows
`|orbOne| = 275264` for `orbOne = lvl 1 · 305530`.  Hence `r` lies in the tree iff `π⁻¹ r ∈ orbOne`,
which (corpus `subLab`) decides whether the transposition `π⁻¹ r` commutes with the root one.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace Fi24Tables

variable {T : Fi24Tables}

/-- membership in the level-1 tree -/
@[expose] def inO1 (T : Fi24Tables) (r : ℕ) : Prop := T.pos 1 r < T.cnt 1 ∧ T.PT 1 (T.pos 1 r) = r

instance (T : Fi24Tables) (r : ℕ) : Decidable (T.inO1 r) := by unfold inO1; infer_instance

theorem pi_zero (T : Fi24Tables) : app T.π 0 = 0 := by
  have := T.hπ 0 (by norm_num)
  rwa [show CFSG.Sporadic.Fi24.Native.chainBase[0]! = 0 from chainBase_zero] at this

theorem piinv_zero (T : Fi24Tables) : app T.π⁻¹ 0 = 0 := by
  have := app_inv_app T.π 0
  rwa [pi_zero] at this

theorem idx_lt (g : J) {i : ℕ} (hi : i < 306936) : idx 306936 g i < 306936 := by
  rw [idx_of_lt g hi]; exact (g • (⟨i, hi⟩ : Fin 306936)).isLt

theorem Lt_eq (T : Fi24Tables) {l : ℕ} (hl : l < 26) {y : ℕ} (hy : y < 306936) :
    T.Lt l y = app T.π (idx 306936 (letG l) (app T.π⁻¹ y)) := by
  rw [T.h_letter l hl y hy, letters_rep hl (app_lt _ hy)]

theorem pt_lt (C : T.Checks) {i : ℕ} (hi : i < 6) : ∀ k, k < T.cnt i → T.PT i k < 306936 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h0 : k = 0
    · subst h0; rw [C.ptRoot i hi]; omega
    · obtain ⟨hp, hl⟩ := C.shape i hi k hk (by omega)
      have hpl := ih (T.par i k) hp (by omega)
      rw [C.ptStep i hi k hk (by omega), Lt_eq T hl hpl]
      exact app_lt _ (idx_lt _ (app_lt _ hpl))

theorem letG_mem_lvl (C : T.Checks) {k : ℕ} (hk : k < T.cnt 1) (hk0 : 0 < k) :
    letG (T.lab 1 k) ∈ lvl 1 := by
  obtain ⟨_, hl⟩ := C.shape 1 (by norm_num) k hk hk0
  rw [← lvl_one_iff]
  have h1 := C.fixl 1 (by norm_num) k hk hk0 0 (by norm_num)
  rw [Lt_eq T hl (by norm_num), piinv_zero T] at h1
  have h2 := congrArg (app T.π⁻¹) h1
  rw [app_inv_app, piinv_zero T] at h2
  exact h2

/-- the corpus point of a node of the level-1 tree -/
@[expose] def xk (T : Fi24Tables) (k : ℕ) : ℕ := app T.π⁻¹ (T.PT 1 k)

theorem xk_step (C : T.Checks) {k : ℕ} (hk : k < T.cnt 1) (hk0 : 0 < k) :
    T.xk k = idx 306936 (letG (T.lab 1 k)) (T.xk (T.par 1 k)) := by
  obtain ⟨hp, hl⟩ := C.shape 1 (by norm_num) k hk hk0
  have hpl := pt_lt C (i := 1) (by norm_num) (T.par 1 k) (by omega)
  unfold xk
  rw [C.ptStep 1 (by norm_num) k hk hk0, Lt_eq T hl hpl, app_inv_app]

theorem xk_root (C : T.Checks) : T.xk 0 = 305530 := by
  unfold xk
  rw [C.ptRoot 1 (by norm_num)]
  have := T.hπ 1 (by norm_num)
  rw [show CFSG.Sporadic.Fi24.Native.chainBase[1]! = 305530 from chainBase_one] at this
  have h2 := congrArg (app T.π⁻¹) this
  rw [app_inv_app] at h2
  exact h2.symm

theorem xk_lt (C : T.Checks) {k : ℕ} (hk : k < T.cnt 1) : T.xk k < 306936 :=
  app_lt _ (pt_lt C (by norm_num) k hk)

theorem node_mem (C : T.Checks) : ∀ k (hk : k < T.cnt 1),
    (⟨T.xk k, xk_lt C hk⟩ : Fin 306936) ∈ orbOne := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h0 : k = 0
    · subst h0
      refine ⟨1, ?_⟩
      apply Fin.ext
      show ((1 : lvl 1) • (⟨305530, by norm_num⟩ : Fin 306936)).val = T.xk 0
      rw [one_smul, xk_root C]
    · obtain ⟨hp, hl⟩ := C.shape 1 (by norm_num) k hk (by omega)
      obtain ⟨⟨u, hu⟩, hu'⟩ := ih (T.par 1 k) hp (by omega)
      have hg := letG_mem_lvl C hk (by omega)
      refine ⟨⟨letG (T.lab 1 k) * u, (lvl 1).mul_mem hg hu⟩, ?_⟩
      apply Fin.ext
      have e1 : ((letG (T.lab 1 k) * u) • (⟨305530, by norm_num⟩ : Fin 306936)) =
          letG (T.lab 1 k) • (u • (⟨305530, by norm_num⟩ : Fin 306936)) := mul_smul _ _ _
      have e2 : u • (⟨305530, by norm_num⟩ : Fin 306936) = ⟨T.xk (T.par 1 k), xk_lt C (by omega)⟩ := hu'
      change ((letG (T.lab 1 k) * u) • (⟨305530, by norm_num⟩ : Fin 306936)).val = _
      rw [e1, e2, ← idx_of_lt _ (xk_lt C (by omega : T.par 1 k < T.cnt 1))]
      exact (xk_step C hk (by omega)).symm

theorem inO1_iff (C : T.Checks) {r : ℕ} (hr : r < 306936) :
    T.inO1 r ↔ (⟨app T.π⁻¹ r, app_lt _ hr⟩ : Fin 306936) ∈ orbOne := by
  have hc : T.cnt 1 = 275264 := by simpa using T.hcnt 1 (by norm_num)
  let g : Fin (T.cnt 1) → Fin 306936 := fun k => ⟨T.xk k, xk_lt C k.2⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have h1 : T.xk a = T.xk b := congrArg Fin.val hab
    have h2 : T.PT 1 a = T.PT 1 b := by
      have := congrArg (app T.π) h1
      unfold xk at this
      rwa [app_app_inv, app_app_inv] at this
    apply Fin.ext
    rw [← C.posl 1 (by norm_num) a a.2, ← C.posl 1 (by norm_num) b b.2, h2]
  have hsub : Set.range g ⊆ orbOne := by
    rintro _ ⟨k, rfl⟩
    exact node_mem C k k.2
  have hcard : (Set.range g).ncard = 275264 := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin, hc]
  have hO : orbOne.ncard = 275264 := by
    rw [← Nat.card_coe_set_eq]; exact card_orbOne
  have heq : Set.range g = orbOne :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hO]) (Set.toFinite _)
  rw [← heq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨T.pos 1 r, h1⟩, ?_⟩
    apply Fin.ext
    show T.xk (T.pos 1 r) = _
    unfold xk; rw [h2]
  · rintro ⟨k, hk⟩
    have h1 : T.xk k = app T.π⁻¹ r := congrArg Fin.val hk
    have h2 : T.PT 1 k = r := by
      have := congrArg (app T.π) h1
      unfold xk at this
      rwa [app_app_inv, app_app_inv] at this
    have h3 : T.pos 1 r = k := by rw [← h2]; exact C.posl 1 (by norm_num) k k.2
    refine ⟨by rw [h3]; exact k.2, ?_⟩
    rw [h3]; exact h2

end Fi24Tables

end CFSG.LeanEval.Ore.Fi24S
