module

public import LeanEval.Ore.Lie.ExcSmall.LeviTwo
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.LeviPathOne
public import LeanEval.Ore.Lie.ExcSmall.LeviRankOne
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst

/-! Concrete instances of `levi_unip_factor` for `J = routePJ τ` (G2, F4, E6, E7, E8). -/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LocalAnalysis.ComponentInitial

variable {K : Type} [Field K]

theorem diag_of_act {τ : Tag} {J : Set (Fin τ.rank)} (k : Fin τ.rank) (d : Kˣ)
    (surj : ∃ t ∈ torusGroup τ K, ∀ i ∈ J,
      (t : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1)) =
        ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K) • rootVec τ K (Pi.single i 1)) :
    ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      ∀ i ∈ J, b i = if i = k then d else 1 := by
  classical
  obtain ⟨t, ht, hact⟩ := surj
  obtain ⟨b, rfl⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup ht
  refine ⟨b, ht, fun i hi => ?_⟩
  have h1 := hact i hi
  have hd : ((rootDiagUnit τ b : ModGL τ K) : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1)) =
      ((rootChar b (Pi.single i 1) : Kˣ) : K) • rootVec τ K (Pi.single i 1) :=
    rootDiag_rootVec b (isRoot_single τ i)
  rw [hd, rootChar_single_gen] at h1
  have hne : rootVec τ K (Pi.single i 1) ≠ 0 := by
    rw [rootVec, dif_pos (isRoot_single τ i)]
    intro h
    have := congrArg (fun f => f (Sum.inr ⟨Pi.single i 1, isRoot_single τ i⟩)) h
    simp at this
  have h2 : ((b i : Kˣ) : K) = ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K) := by
    by_contra hne'
    exact hne (by
      have := sub_smul ((b i : Kˣ) : K) ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K)
        (rootVec τ K (Pi.single i 1))
      rw [h1, sub_self] at this
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne'))
  have := Units.ext h2
  rw [this]
  split_ifs <;> simp

theorem diag_of_torus_surj {τ : Tag} (hτ : τ ≠ .D4) (k : Fin τ.rank) (hk : k ∈ routePJ τ) (d : Kˣ) :
    ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      ∀ i ∈ routePJ τ, b i = if i = k then d else 1 :=
  diag_of_act k d (routeP_torus_surj τ hτ (K := K) k hk d)


theorem pathRootsOK_of_check {τ : Tag} {m : ℕ} {node : Fin m → Fin τ.rank}
    (h : ∀ α ∈ rootFinset τ, (∀ j : Fin τ.rank, (∀ a : Fin m, node a ≠ j) → α j = 0) →
      ∃ i k : Fin (m + 1), i ≠ k ∧ α = pathRoot node i k) : PathRootsOK τ node := by
  intro α hα hs
  refine h α (mem_rootFinset.2 hα) fun j hj => hs j ?_
  rintro ⟨a, rfl⟩
  exact hj a rfl

theorem pathRoots2OK_of_check {τ : Tag} {m₁ m₂ : ℕ} {node₁ : Fin m₁ → Fin τ.rank}
    {node₂ : Fin m₂ → Fin τ.rank}
    (h : ∀ α ∈ rootFinset τ, (∀ j : Fin τ.rank, (∀ a : Fin m₁, node₁ a ≠ j) →
        (∀ b : Fin m₂, node₂ b ≠ j) → α j = 0) →
      (∃ i k : Fin (m₁ + 1), i ≠ k ∧ α = pathRoot node₁ i k) ∨
      (∃ i k : Fin (m₂ + 1), i ≠ k ∧ α = pathRoot node₂ i k)) : PathRoots2OK τ node₁ node₂ := by
  intro α hα hs
  refine h α (mem_rootFinset.2 hα) fun j hj₁ hj₂ => hs j ?_
  rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · exact hj₁ a rfl
  · exact hj₂ b rfl

/-- G2: `J = {1}` -/
@[expose] def nodeG2 : Fin 1 → Fin Tag.G2.rank := fun _ => ⟨1, by decide⟩

theorem pathRootsOK_G2 : PathRootsOK Tag.G2 nodeG2 := by
  apply pathRootsOK_of_check
  decide +kernel



@[expose] def nodeE7 : Fin 6 → Fin Tag.E7.rank := fun a =>
  ⟨(![0, 2, 3, 4, 5, 6] : Fin 6 → ℕ) a, by revert a; decide⟩
@[expose] def nodeE8 : Fin 7 → Fin Tag.E8.rank := fun a =>
  ⟨(![0, 2, 3, 4, 5, 6, 7] : Fin 7 → ℕ) a, by revert a; decide⟩
@[expose] def nodeF4a : Fin 1 → Fin Tag.F4.rank := fun a =>
  ⟨(![0] : Fin 1 → ℕ) a, by revert a; decide⟩
@[expose] def nodeF4b : Fin 2 → Fin Tag.F4.rank := fun a =>
  ⟨(![2, 3] : Fin 2 → ℕ) a, by revert a; decide⟩
@[expose] def nodeE6a : Fin 1 → Fin Tag.E6.rank := fun a =>
  ⟨(![0] : Fin 1 → ℕ) a, by revert a; decide⟩
@[expose] def nodeE6b : Fin 4 → Fin Tag.E6.rank := fun a =>
  ⟨(![1, 3, 4, 5] : Fin 4 → ℕ) a, by revert a; decide⟩

theorem isPath_E7 : IsPath Tag.E7 6 nodeE7 := ⟨by decide, by decide, by decide⟩
theorem isPath_E8 : IsPath Tag.E8 7 nodeE8 := ⟨by decide, by decide, by decide⟩
theorem isPath_F4b : IsPath Tag.F4 2 nodeF4b := ⟨by decide, by decide, by decide⟩
theorem isPath_E6b : IsPath Tag.E6 4 nodeE6b := ⟨by decide, by decide, by decide⟩
theorem isPath_F4a : IsPath Tag.F4 1 nodeF4a := ⟨by decide, by decide, by decide⟩
theorem isPath_E6a : IsPath Tag.E6 1 nodeE6a := ⟨by decide, by decide, by decide⟩

theorem pathRootsOK_E7 : PathRootsOK Tag.E7 nodeE7 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_E8 : PathRootsOK Tag.E8 nodeE8 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4b : PathRootsOK Tag.F4 nodeF4b := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_E6b : PathRootsOK Tag.E6 nodeE6b := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRoots2OK_F4 : PathRoots2OK Tag.F4 nodeF4a nodeF4b := by
  apply pathRoots2OK_of_check
  decide +kernel

theorem pathRoots2OK_E6 : PathRoots2OK Tag.E6 nodeE6a nodeE6b := by
  apply pathRoots2OK_of_check
  decide +kernel

theorem orth_F4 : (∀ a b, Tag.F4.cartan (nodeF4a a) (nodeF4b b) = 0) ∧
    (∀ a b, Tag.F4.cartan (nodeF4b b) (nodeF4a a) = 0) := ⟨by decide, by decide⟩

theorem orth_E6 : (∀ a b, Tag.E6.cartan (nodeE6a a) (nodeE6b b) = 0) ∧
    (∀ a b, Tag.E6.cartan (nodeE6b b) (nodeE6a a) = 0) := ⟨by decide, by decide⟩


theorem routePJ_eq_pathSet {τ : Tag} {m : ℕ} {node : Fin m → Fin τ.rank}
    (h : ∀ i : Fin τ.rank, (i ≠ routePNode τ ↔ ∃ a, node a = i)) : routePJ τ = pathSet node := by
  ext i
  exact h i

theorem routePJ_eq_pathSet_two {τ : Tag} {m₁ m₂ : ℕ} {node₁ : Fin m₁ → Fin τ.rank}
    {node₂ : Fin m₂ → Fin τ.rank}
    (h : ∀ i : Fin τ.rank, (i ≠ routePNode τ ↔ (∃ a, node₁ a = i) ∨ (∃ b, node₂ b = i))) :
    routePJ τ = pathSet node₁ ∪ pathSet node₂ := by
  ext i
  exact h i

theorem hT_single {τ : Tag} {J : Set (Fin τ.rank)}
    (hdiag : ∀ k ∈ J, ∀ d : Kˣ, ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      ∀ i ∈ J, b i = if i = k then d else 1) {m : ℕ} {node : Fin m → Fin τ.rank}
    (hJ : J = pathSet node) (hinj : Function.Injective node) (hm : 0 < m) (d : Kˣ) :
    ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧ b (node ⟨0, hm⟩) = d ∧
      ∀ a : Fin m, a ≠ ⟨0, hm⟩ → b (node a) = 1 := by
  classical
  have hk : node ⟨0, hm⟩ ∈ J := by rw [hJ]; exact ⟨_, rfl⟩
  obtain ⟨b, hb, hb'⟩ := hdiag _ hk d
  refine ⟨b, hb, ?_, fun a ha => ?_⟩
  · rw [hb' _ hk]; simp
  · have : node a ∈ J := by rw [hJ]; exact ⟨_, rfl⟩
    rw [hb' _ this, if_neg]
    intro h
    exact ha (hinj h)

theorem hT_two {τ : Tag} {J : Set (Fin τ.rank)}
    (hdiag : ∀ k ∈ J, ∀ d : Kˣ, ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      ∀ i ∈ J, b i = if i = k then d else 1) {m₁ m₂ : ℕ} {node₁ : Fin m₁ → Fin τ.rank}
    {node₂ : Fin m₂ → Fin τ.rank}
    (hJ : J = pathSet node₁ ∪ pathSet node₂) (hinj₁ : Function.Injective node₁)
    (hinj₂ : Function.Injective node₂)
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (d₁ d₂ : Kˣ) :
    ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      b (node₁ ⟨0, hm₁⟩) = d₁ ∧ b (node₂ ⟨0, hm₂⟩) = d₂ ∧
      (∀ a : Fin m₁, a ≠ ⟨0, hm₁⟩ → b (node₁ a) = 1) ∧ (∀ a : Fin m₂, a ≠ ⟨0, hm₂⟩ → b (node₂ a) = 1) := by
  classical
  have h1 : ∀ a, node₁ a ∈ J := fun a => by rw [hJ]; exact Or.inl ⟨a, rfl⟩
  have h2 : ∀ b, node₂ b ∈ J := fun b => by rw [hJ]; exact Or.inr ⟨b, rfl⟩
  have hne : ∀ a b, node₁ a ≠ node₂ b := fun a b e =>
    pathSet_disjoint node₁ node₂ horth ⟨a, rfl⟩ ⟨b, e.symm⟩
  obtain ⟨b₁, hb₁, hb₁'⟩ := hdiag _ (h1 ⟨0, hm₁⟩) d₁
  obtain ⟨b₂, hb₂, hb₂'⟩ := hdiag _ (h2 ⟨0, hm₂⟩) d₂
  refine ⟨b₁ * b₂, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [rootDiagUnit_mul]; exact mul_mem hb₁ hb₂
  · simp only [Pi.mul_apply]
    rw [hb₁' _ (h1 _), hb₂' _ (h1 _), if_neg (hne _ _)]; simp
  · simp only [Pi.mul_apply]
    rw [hb₁' _ (h2 _), hb₂' _ (h2 _), if_neg (fun e => hne _ _ e.symm)]; simp
  · simp only [Pi.mul_apply]
    rw [hb₁' _ (h1 _), hb₂' _ (h1 _), if_neg (fun e => ha (hinj₁ e)), if_neg (hne _ _)]; simp
  · simp only [Pi.mul_apply]
    rw [hb₁' _ (h2 _), hb₂' _ (h2 _), if_neg (fun e => hne _ _ e.symm),
      if_neg (fun e => ha (hinj₂ e))]; simp


section Final

variable [Finite K]

theorem levi_G2 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.G2 K}
    (hv : v ∈ negLeviUnipotent Tag.G2 K (routePJ Tag.G2))
    (hu : u ∈ parabolicLeviUnipotent Tag.G2 K (routePJ Tag.G2)) :
    ∃ b₁ n : ModGL Tag.G2 K, b₁ ∈ parabolicLevi Tag.G2 K (routePJ Tag.G2) ∧
      n ∈ parabolicLevi Tag.G2 K (routePJ Tag.G2) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.G2 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : routePJ Tag.G2 = pathSet nodeG2 := routePJ_eq_pathSet (by decide)
  have hinj : Function.Injective nodeG2 := by decide
  have hT := fun d => hT_single (K := K) (fun k hk d => diag_of_torus_surj (by decide) k hk d) hJ hinj (by decide : 0 < 1) d
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_path hK (by decide : 0 < 1) pathRootsOK_G2 (isPath_one _)
    (pathHomSpec_one (K := K) (τ := Tag.G2) ⟨1, by decide⟩) hT hv hu


theorem levi_E7 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.E7 K}
    (hv : v ∈ negLeviUnipotent Tag.E7 K (routePJ Tag.E7))
    (hu : u ∈ parabolicLeviUnipotent Tag.E7 K (routePJ Tag.E7)) :
    ∃ b₁ n : ModGL Tag.E7 K, b₁ ∈ parabolicLevi Tag.E7 K (routePJ Tag.E7) ∧
      n ∈ parabolicLevi Tag.E7 K (routePJ Tag.E7) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.E7 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : routePJ Tag.E7 = pathSet nodeE7 := routePJ_eq_pathSet (by decide)
  have hinj : Function.Injective nodeE7 := by decide
  have hT := fun d => hT_single (K := K) (fun k hk d => diag_of_torus_surj (by decide) k hk d) hJ hinj (by decide : 0 < 6) d
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_E7 pathRootsOK_E7 (Or.inr rfl)
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_path hK (by decide : 0 < 6) pathRootsOK_E7 isPath_E7 hspec2 hT hv hu

theorem levi_E8 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.E8 K}
    (hv : v ∈ negLeviUnipotent Tag.E8 K (routePJ Tag.E8))
    (hu : u ∈ parabolicLeviUnipotent Tag.E8 K (routePJ Tag.E8)) :
    ∃ b₁ n : ModGL Tag.E8 K, b₁ ∈ parabolicLevi Tag.E8 K (routePJ Tag.E8) ∧
      n ∈ parabolicLevi Tag.E8 K (routePJ Tag.E8) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.E8 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : routePJ Tag.E8 = pathSet nodeE8 := routePJ_eq_pathSet (by decide)
  have hinj : Function.Injective nodeE8 := by decide
  have hT := fun d => hT_single (K := K) (fun k hk d => diag_of_torus_surj (by decide) k hk d) hJ hinj (by decide : 0 < 7) d
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_E8 pathRootsOK_E8 (Or.inr rfl)
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_path hK (by decide : 0 < 7) pathRootsOK_E8 isPath_E8 hspec2 hT hv hu

theorem levi_F4 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.F4 K}
    (hv : v ∈ negLeviUnipotent Tag.F4 K (routePJ Tag.F4))
    (hu : u ∈ parabolicLeviUnipotent Tag.F4 K (routePJ Tag.F4)) :
    ∃ b₁ n : ModGL Tag.F4 K, b₁ ∈ parabolicLevi Tag.F4 K (routePJ Tag.F4) ∧
      n ∈ parabolicLevi Tag.F4 K (routePJ Tag.F4) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.F4 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : routePJ Tag.F4 = pathSet nodeF4a ∪ pathSet nodeF4b :=
    routePJ_eq_pathSet_two (by decide)
  have hinj₁ : Function.Injective nodeF4a := by decide
  have hinj₂ : Function.Injective nodeF4b := by decide
  have hT := fun d₁ d₂ => hT_two (K := K) (fun k hk d => diag_of_torus_surj (by decide) k hk d) hJ hinj₁ hinj₂ orth_F4.1
    (by decide : 0 < 1) (by decide : 0 < 2) d₁ d₂
  have hA : nodeF4a = fun _ => ⟨0, by decide⟩ := by funext a; fin_cases a; rfl
  have hspec : PathHomSpec (K := K) nodeF4a (fun _ _ => 1)
      (simpleRootSL2 Tag.F4 K ⟨0, by decide⟩ : Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.F4 K) := by
    rw [hA]; exact pathHomSpec_one (K := K) (τ := Tag.F4) _
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_F4b pathRootsOK_F4b (Or.inl (by decide))
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_two hK (by decide) (by decide) isPath_F4a isPath_F4b orth_F4.1 orth_F4.2 pathRoots2OK_F4
    hspec hspec2 hT hv hu

theorem levi_E6 (hK : 4 ≤ Nat.card K) {v u : ModGL Tag.E6 K}
    (hv : v ∈ negLeviUnipotent Tag.E6 K (routePJ Tag.E6))
    (hu : u ∈ parabolicLeviUnipotent Tag.E6 K (routePJ Tag.E6)) :
    ∃ b₁ n : ModGL Tag.E6 K, b₁ ∈ parabolicLevi Tag.E6 K (routePJ Tag.E6) ∧
      n ∈ parabolicLevi Tag.E6 K (routePJ Tag.E6) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule Tag.E6 K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hJ : routePJ Tag.E6 = pathSet nodeE6a ∪ pathSet nodeE6b :=
    routePJ_eq_pathSet_two (by decide)
  have hinj₁ : Function.Injective nodeE6a := by decide
  have hinj₂ : Function.Injective nodeE6b := by decide
  have hT := fun d₁ d₂ => hT_two (K := K) (fun k hk d => diag_of_torus_surj (by decide) k hk d) hJ hinj₁ hinj₂ orth_E6.1
    (by decide : 0 < 1) (by decide : 0 < 4) d₁ d₂
  have hA : nodeE6a = fun _ => ⟨0, by decide⟩ := by funext a; fin_cases a; rfl
  have hspec : PathHomSpec (K := K) nodeE6a (fun _ _ => 1)
      (simpleRootSL2 Tag.E6 K ⟨0, by decide⟩ : Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.E6 K) := by
    rw [hA]; exact pathHomSpec_one (K := K) (τ := Tag.E6) _
  obtain ⟨ε, π, hspec2⟩ := path_hom_ct (K := K) isPath_E6b pathRootsOK_E6b (Or.inr rfl)
  rw [hJ] at hv hu ⊢
  exact levi_unip_factor_two hK (by decide) (by decide) isPath_E6a isPath_E6b orth_E6.1 orth_E6.2 pathRoots2OK_E6
    hspec hspec2 hT hv hu


/-- `levi_unip_factor` for the route-P Levis `J = routePJ τ`, all types except `D4`. -/
theorem levi_routeP (τ : Tag) (hτ : τ ≠ .D4) (hK : 4 ≤ Nat.card K) {v u : ModGL τ K}
    (hv : v ∈ negLeviUnipotent τ K (routePJ τ))
    (hu : u ∈ parabolicLeviUnipotent τ K (routePJ τ)) :
    ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K (routePJ τ) ∧
      n ∈ parabolicLevi τ K (routePJ τ) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  cases τ
  · exact levi_G2 hK hv hu
  · exact levi_F4 hK hv hu
  · exact absurd rfl hτ
  · exact levi_E6 hK hv hu
  · exact levi_E7 hK hv hu
  · exact levi_E8 hK hv hu

end Final

end CFSG.LeanEval.Ore.ExcSmall
