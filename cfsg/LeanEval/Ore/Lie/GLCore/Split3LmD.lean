module

public import LeanEval.Ore.Lie.GLCore.Split3LmC

/-!
# The events `B_c` and `B_4` (paper proof §2)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem mkL_eq_on (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (f : Y.dualAnnihilator × Y.dualAnnihilator) (i : Fin 2) :
    ∀ y ∈ Y, mkL Y ℓ0 f i y = ℓ0 i y := by
  intro y hy
  fin_cases i
  · have := (Submodule.mem_dualAnnihilator _).mp f.1.2 y hy
    simp [mkL, this]
  · have := (Submodule.mem_dualAnnihilator _).mp f.2.2 y hy
    simp [mkL, this]

theorem Wsp_le_Ysp (A : V →ₗ[K] V) (x : Fin 2 → V) : (Wsp x : Submodule K V) ≤ Ysp A x :=
  le_sup_left

theorem Tsp_le_Ysp (A : V →ₗ[K] V) (x : Fin 2 → V) : Tsp A x ≤ Ysp A x :=
  le_sup_right

/-- The prescribed values (B1), (B2) hold for every `mkL f`. -/
theorem mkL_presc (A : V →ₗ[K] V) (x : Fin 2 → V) (ℓ0 : Fin 2 → Module.Dual K V)
    (h0 : ∀ i j, ℓ0 i (x j) = (if i = j then 1 else 0) ∧ ℓ0 i (shf A 1 (x j)) = 0)
    (f : (Ysp A x).dualAnnihilator × (Ysp A x).dualAnnihilator) (i j : Fin 2) :
    mkL (Ysp A x) ℓ0 f i (x j) = (if i = j then 1 else 0) ∧
      mkL (Ysp A x) ℓ0 f i (shf A 1 (x j)) = 0 := by
  have hx : x j ∈ Ysp A x := Wsp_le_Ysp A x (Submodule.subset_span ⟨j, rfl⟩)
  have hTx : shf A 1 (x j) ∈ Ysp A x :=
    Tsp_le_Ysp A x ⟨x j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  rw [mkL_eq_on _ _ f i _ hx, mkL_eq_on _ _ f i _ hTx]
  exact h0 i j

/-- `Lm c0 = 0`. -/
@[expose] def Bc [FiniteDimensional K V] (A : V ≃ₗ[K] V) (x : Fin 2 → V)
    (ℓ0 : Fin 2 → Module.Dual K V) (c0 : V) :
    Set ((Ysp (A : V →ₗ[K] V) x).dualAnnihilator × (Ysp (A : V →ₗ[K] V) x).dualAnnihilator) :=
  {f | ∀ i, mkL (Ysp (A : V →ₗ[K] V) x) ℓ0 f i c0 = 0}

/-- `Lm T = 0`. -/
@[expose] def B4 [FiniteDimensional K V] (A : V ≃ₗ[K] V) (x : Fin 2 → V)
    (ℓ0 : Fin 2 → Module.Dual K V) :
    Set ((Ysp (A : V →ₗ[K] V) x).dualAnnihilator × (Ysp (A : V →ₗ[K] V) x).dualAnnihilator) :=
  {f | ∀ i, ∀ v, mkL (Ysp (A : V →ₗ[K] V) x) ℓ0 f i (shf (A : V →ₗ[K] V) 1 v) = 0}

theorem Bc_bound [Finite K] (hq : Nat.card K = 3) [FiniteDimensional K V] (A : V ≃ₗ[K] V)
    (c0 : V) (r0 : Module.Dual K V) (x : Fin 2 → V) (hx : WGood A c0 r0 x)
    (ℓ0 : Fin 2 → Module.Dual K V)
    (h0 : ∀ i j, ℓ0 i (x j) = (if i = j then 1 else 0) ∧ ℓ0 i (shf (A : V →ₗ[K] V) 1 (x j)) = 0) :
    9 * Nat.card (Bc A x ℓ0 c0) ≤ Nat.card (Ysp (A : V →ₗ[K] V) x).dualAnnihilator ^ 2 := by
  by_cases hcY : c0 ∈ Ysp (A : V →ₗ[K] V) x
  · have : Bc A x ℓ0 c0 = ∅ := by
      ext f
      simp only [Bc, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hf
      obtain ⟨w, hw, t, ht, hwt⟩ := Submodule.mem_sup.mp hcY
      have hP := mkL_presc (A : V →ₗ[K] V) x ℓ0 h0 f
      have hw0 : w = 0 := by
        refine W_detect x (mkL _ ℓ0 f) (fun i j => (hP i j).1) hx.indep w hw (fun i => ?_)
        have h1 := hf i
        rw [← hwt, map_add] at h1
        have h2 := TW_kill (A : V →ₗ[K] V) x (mkL _ ℓ0 f) (fun i j => (hP i j).2) t ht i
        rw [h2, add_zero] at h1
        exact h1
      rw [hw0, zero_add] at hwt
      exact hx.h3 (hwt ▸ ht)
    rw [this]
    simp
  · have hsub : Bc A x ℓ0 c0 ⊆ evZero (Ysp (A : V →ₗ[K] V) x) ℓ0 (Submodule.span K {c0}) := by
      intro f hf i u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul, hf i, smul_zero]
    have hlt : Ysp (A : V →ₗ[K] V) x < Ysp (A : V →ₗ[K] V) x ⊔ Submodule.span K {c0} :=
      lt_of_le_of_ne le_sup_left (fun h => hcY (h ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self c0)))
    have hD := Submodule.finrank_lt_finrank_of_lt hlt
    calc 9 * Nat.card (Bc A x ℓ0 c0) ≤ 9 * Nat.card (evZero _ ℓ0 (Submodule.span K {c0})) :=
          Nat.mul_le_mul_left _ (card_mono hsub)
      _ ≤ _ := bound_zero hq _ ℓ0 _ (by omega)

theorem B4_bound [Finite K] (hq : Nat.card K = 3) [FiniteDimensional K V] (A : V ≃ₗ[K] V)
    (c0 : V) (r0 : Module.Dual K V) (x : Fin 2 → V) (hx : WGood A c0 r0 x)
    (ℓ0 : Fin 2 → Module.Dual K V)
    (h0 : ∀ i j, ℓ0 i (x j) = (if i = j then 1 else 0) ∧ ℓ0 i (shf (A : V →ₗ[K] V) 1 (x j)) = 0)
    (hρ : 2 ≤ finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) 1))) :
    9 * Nat.card (B4 A x ℓ0) ≤ Nat.card (Ysp (A : V →ₗ[K] V) x).dualAnnihilator ^ 2 := by
  set T := shf (A : V →ₗ[K] V) 1 with hT
  by_cases hWR : (Wsp x : Submodule K V) ⊓ LinearMap.range T = ⊥
  · have hsub : B4 A x ℓ0 ⊆ evZero (Ysp (A : V →ₗ[K] V) x) ℓ0 (LinearMap.range T) := by
      intro f hf i u hu
      obtain ⟨v, rfl⟩ := hu
      exact hf i v
    have hnle : ¬ LinearMap.range T ≤ Ysp (A : V →ₗ[K] V) x := by
      intro hle
      have hle2 : LinearMap.range T ≤ Tsp (A : V →ₗ[K] V) x := by
        intro y hy
        obtain ⟨w, hw, t, ht, hwt⟩ := Submodule.mem_sup.mp (hle hy)
        have htR : t ∈ LinearMap.range T := by
          obtain ⟨w', _, rfl⟩ := ht
          exact ⟨w', rfl⟩
        have hwR : w ∈ LinearMap.range T := by
          have : w = y - t := by rw [← hwt]; abel
          rw [this]
          exact Submodule.sub_mem _ hy htR
        have hw0 : w = 0 := by
          have : w ∈ (Wsp x : Submodule K V) ⊓ LinearMap.range T := ⟨hw, hwR⟩
          rw [hWR] at this
          exact (Submodule.mem_bot K).mp this
        rw [← hwt, hw0, zero_add]
        exact ht
      have h1 := Submodule.finrank_mono hle2
      have h2 : finrank K ↥(Tsp (A : V →ₗ[K] V) x) ≤ 2 :=
        le_trans (Submodule.finrank_map_le _ _) (finrank_Wsp_le x)
      by_cases hr2 : finrank K ↥(LinearMap.range T) = 2
      · have := hx.h2 hr2
        omega
      · omega
    have hlt : Ysp (A : V →ₗ[K] V) x < Ysp (A : V →ₗ[K] V) x ⊔ LinearMap.range T :=
      lt_of_le_of_ne le_sup_left (fun h => hnle (h ▸ le_sup_right))
    have hD := Submodule.finrank_lt_finrank_of_lt hlt
    calc 9 * Nat.card (B4 A x ℓ0) ≤ 9 * Nat.card (evZero (Ysp (A : V →ₗ[K] V) x) ℓ0 (LinearMap.range T)) :=
          Nat.mul_le_mul_left _ (card_mono hsub)
      _ ≤ _ := bound_zero hq _ ℓ0 _ (by omega)
  · have : B4 A x ℓ0 = ∅ := by
      ext f
      simp only [B4, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hf
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWR
      obtain ⟨v, hv⟩ := hw.2
      have hP := mkL_presc (A : V →ₗ[K] V) x ℓ0 h0 f
      apply hw0
      refine W_detect x (mkL _ ℓ0 f) (fun i j => (hP i j).1) hx.indep w hw.1 (fun i => ?_)
      rw [← hv]
      exact hf i v
    rw [this]
    simp

end CFSG.LeanEval.Ore.GLCore
