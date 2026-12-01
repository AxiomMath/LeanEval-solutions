module

public import CFSG.ClassicalInvolution.WeakCT.Amalgam
public import CFSG.LieType.Chevalley.LangRootRankOne
public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import CFSG.LieType.Chevalley.SubsystemComponent
public import CFSG.LieType.Chevalley.IntrinsicSimplePairs

/-!
# Curtis–Tits gluing: a hom `SL_{m+1}(K) → G` from SL₂-blocks and SL₃-blocks
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.ClassicalInvolution.WeakCT CFSG.LieType.CurtisTits CFSG.LieType.Universal.SpecialLinear
open scoped MatrixGroups

variable {K : Type} [Field K] {m : ℕ} {Y : Type} [Group Y]

/-- Universal property of `SL_{m+1}(K)` as the amalgam of its rank ≤ 2 Levi subgroups. -/
theorem ct_hom (F : CTFamily K Y m) :
    ∃ ψ : SL(m + 1, K) →* Y, ∀ (i : Fin m) (A : SL(2, K)), ψ (blockSL2 K m i A) = F.ι i A := by
  obtain ⟨φ, hφc, hφ⟩ := exists_compatible_family F
  obtain ⟨ψ, hψ, -⟩ := (isUniversalCompletion_specialLinear.{0} m K) Y φ hφc
  refine ⟨ψ, fun i A => ?_⟩
  have hmem : blockSL2 K m i A ∈ levi (rootGroup m K) ({i} : Finset (Fin m)) :=
    blockSL2_mem_levi (Finset.mem_singleton_self i) A
  have hJ : ({i} : Finset (Fin m)).card ≤ 2 := by simp
  have h1 := hψ ⟨{i}, hJ⟩ ⟨blockSL2 K m i A, hmem⟩
  exact h1.trans (hφ ⟨{i}, hJ⟩ i (Finset.mem_singleton_self i) _ A rfl)


section Commute

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial

variable {G : Type} [Group G]

/-- Two homs out of `SL₂` commute if they commute on the unipotent generators. -/
theorem commute_of_gens (f g : SL(2, K) →* G)
    (h : ∀ a b : K, Commute (f (sl2Upper K a)) (g (sl2Upper K b)) ∧
      Commute (f (sl2Upper K a)) (g (sl2Lower K b)) ∧
      Commute (f (sl2Lower K a)) (g (sl2Upper K b)) ∧
      Commute (f (sl2Lower K a)) (g (sl2Lower K b))) (A B : SL(2, K)) :
    Commute (f A) (g B) := by
  have hcl : Subgroup.closure (Set.range (sl2Upper K) ∪ Set.range (sl2Lower K)) = ⊤ :=
    sl2_closure_upper_lower
  have step : ∀ a : SL(2, K), a ∈ Set.range (sl2Upper K) ∪ Set.range (sl2Lower K) →
      ∀ B : SL(2, K), Commute (f a) (g B) := by
    intro a ha B
    have hB : B ∈ Subgroup.closure (Set.range (sl2Upper K) ∪ Set.range (sl2Lower K)) := by
      rw [hcl]; exact Subgroup.mem_top B
    induction hB using Subgroup.closure_induction with
    | mem b hb =>
      rcases ha with ⟨a', rfl⟩ | ⟨a', rfl⟩ <;> rcases hb with ⟨b', rfl⟩ | ⟨b', rfl⟩
      · exact (h a' b').1
      · exact (h a' b').2.1
      · exact (h a' b').2.2.1
      · exact (h a' b').2.2.2
    | one => rw [map_one]; exact Commute.one_right _
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
    | inv x _ hx => rw [map_inv]; exact hx.inv_right
  have hA : A ∈ Subgroup.closure (Set.range (sl2Upper K) ∪ Set.range (sl2Lower K)) := by
    rw [hcl]; exact Subgroup.mem_top A
  induction hA using Subgroup.closure_induction with
  | mem a ha => exact step a ha B
  | one => rw [map_one]; exact Commute.one_left _
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
  | inv x _ hx => rw [map_inv]; exact hx.inv_left

theorem commute_simpleRootSL2 {τ : Tag} {i j : Fin τ.rank} (hij : i ≠ j) (h0 : τ.cartan i j = 0)
    (A B : SL(2, K)) :
    Commute (simpleRootSL2 τ K i A) (simpleRootSL2 τ K j B) := by
  refine commute_of_gens (simpleRootSL2 τ K i) (simpleRootSL2 τ K j) (fun a b => ?_) A B
  have eu : ∀ (k : Fin τ.rank) (c : K), simpleRootSL2 τ K k (sl2Upper K c) = xUnit τ K k c :=
    fun k c => simpleRootSL2_uSL k c
  have el : ∀ (k : Fin τ.rank) (c : K), simpleRootSL2 τ K k (sl2Lower K c) = yUnit τ K k c :=
    fun k c => simpleRootSL2_vSL k c
  simp only [eu, el]
  exact ⟨SubsysComp.commute_xUnit_xUnit_of_cartan_eq_zero hij h0 a b, commute_xUnit_yUnit_of_ne' hij a b,
    (commute_xUnit_yUnit_of_ne' hij.symm b a).symm,
    SubsysComp.commute_yUnit_yUnit_of_cartan_eq_zero hij h0 a b⟩

end Commute

section Family

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial

theorem sl2Upper_eq_transvection (c : K) :
    sl2Upper K c = Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) c := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Upper, Matrix.transvection, Matrix.single_apply]

theorem sl2Lower_eq_transvection (c : K) :
    sl2Lower K c = Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) c := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Lower, Matrix.transvection, Matrix.single_apply]

theorem ctFamily_of_a2 {τ : Tag} {node : Fin m → Fin τ.rank} (hp : IsPath τ m node)
    (hθ : ∀ (i : Fin m) (h : i.val + 1 < m), ∃ θ : SL(3, K) →* ModGL τ K,
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) c) =
        xUnit τ K (node i) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 0 by decide) c) =
        yUnit τ K (node i) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (1 : Fin 3) ≠ 2 by decide) c) =
        xUnit τ K (node ⟨i.val + 1, h⟩) c) ∧
      (∀ c, θ (Matrix.SpecialLinearGroup.transvection (show (2 : Fin 3) ≠ 1 by decide) c) =
        yUnit τ K (node ⟨i.val + 1, h⟩) c)) :
    ∃ F : CTFamily K (ModGL τ K) m, ∀ i, F.ι i = simpleRootSL2 τ K (node i) := by
  classical
  refine ⟨⟨fun i => simpleRootSL2 τ K (node i),
    fun i => if h : i.val + 1 < m then (hθ i h).choose else 1, ?_, ?_, ?_⟩, fun i => rfl⟩
  · intro i h
    simp only [dif_pos h]
    obtain ⟨h1, h2, -, -⟩ := (hθ i h).choose_spec
    refine MonoidHom.eq_of_eqOn_dense sl2_closure_upper_lower ?_
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [MonoidHom.comp_apply]
      have : blockSL K 3 2 0 (by omega) (sl2Upper K c) = Matrix.SpecialLinearGroup.transvection
          (show (0 : Fin 3) ≠ 1 by decide) c := by
        rw [sl2Upper_eq_transvection]
        exact blockSL2_transvection_up (n := 2) (0 : Fin 2) c
      rw [this, h1]; exact (simpleRootSL2_uSL _ c).symm
    · rw [MonoidHom.comp_apply]
      have : blockSL K 3 2 0 (by omega) (sl2Lower K c) = Matrix.SpecialLinearGroup.transvection
          (show (1 : Fin 3) ≠ 0 by decide) c := by
        rw [sl2Lower_eq_transvection]
        exact blockSL2_transvection_down (n := 2) (0 : Fin 2) c
      rw [this, h2]; exact (simpleRootSL2_vSL _ c).symm
  · intro i h
    simp only [dif_pos h]
    obtain ⟨-, -, h3, h4⟩ := (hθ i h).choose_spec
    refine MonoidHom.eq_of_eqOn_dense sl2_closure_upper_lower ?_
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [MonoidHom.comp_apply]
      have : blockSL K 3 2 1 (by omega) (sl2Upper K c) = Matrix.SpecialLinearGroup.transvection
          (show (1 : Fin 3) ≠ 2 by decide) c := by
        rw [sl2Upper_eq_transvection]
        exact blockSL2_transvection_up (n := 2) (1 : Fin 2) c
      rw [this, h3]; exact (simpleRootSL2_uSL _ c).symm
    · rw [MonoidHom.comp_apply]
      have : blockSL K 3 2 1 (by omega) (sl2Lower K c) = Matrix.SpecialLinearGroup.transvection
          (show (2 : Fin 3) ≠ 1 by decide) c := by
        rw [sl2Lower_eq_transvection]
        exact blockSL2_transvection_down (n := 2) (1 : Fin 2) c
      rw [this, h4]; exact (simpleRootSL2_vSL _ c).symm
  · intro i j hij a b
    have hne : node i ≠ node j := fun e => by
      have := hp.inj e; subst this; omega
    exact (commute_simpleRootSL2 hne (hp.nonadj i j hij).1 a b).eq

end Family

end CFSG.LeanEval.Ore.ExcSmall
