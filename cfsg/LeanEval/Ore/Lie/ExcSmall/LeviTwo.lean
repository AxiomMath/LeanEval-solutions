module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import CFSG.LieType.Chevalley.LangStronglyOrthogonalCommute
public import CFSG.ClassicalGroups.SpecialLinear.CyclicRootGroups

/-!
# Two orthogonal type-A path components (F4: `A₁ × A₂`, E6: `A₁ × A₄`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix
  CFSG.LieType.Steinberg.Adjoint CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.LocalAnalysis.ComponentInitial

variable {τ : Tag} {K : Type} [Field K] {m₁ m₂ : ℕ}

theorem pathRoot_apply_of_notMem (node : Fin m₁ → Fin τ.rank) (i k : Fin (m₁ + 1))
    {j : Fin τ.rank} (hj : j ∉ pathSet node) : pathRoot node i k j = 0 := by
  classical
  unfold pathRoot
  have h : ∀ (a b : Fin (m₁ + 1)), (∑ l : Fin m₁, if a.val ≤ l.val ∧ l.val < b.val then
      (Pi.single (node l) (1 : ℤ) : Fin τ.rank → ℤ) else 0) j = 0 := by
    intro a b
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · have : j ≠ node l := fun e => hj ⟨l, e.symm⟩
      simp [Pi.single_apply, this]
    · simp
  split_ifs
  · exact h i k
  · simp [h k i]

/-- roots supported on the union of two paths lie in one of them -/
@[expose] def PathRoots2OK (τ : Tag) (node₁ : Fin m₁ → Fin τ.rank) (node₂ : Fin m₂ → Fin τ.rank) :
    Prop :=
  ∀ α : Fin τ.rank → ℤ, IsRoot τ α → (∀ j, j ∉ pathSet node₁ ∪ pathSet node₂ → α j = 0) →
    (∃ i k : Fin (m₁ + 1), i ≠ k ∧ α = pathRoot node₁ i k) ∨
      (∃ i k : Fin (m₂ + 1), i ≠ k ∧ α = pathRoot node₂ i k)


/-- all root elements of the path -/
@[expose] def pathGens (K : Type) [Field K] (node : Fin m₁ → Fin τ.rank) : Set (ModGL τ K) :=
  {x | ∃ i k : Fin (m₁ + 1), i ≠ k ∧ ∃ c : K, x = pinnedX τ K (pathRoot node i k) c}

theorem path_range_le_closure {ε : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ} {node : Fin m₁ → Fin τ.rank}
    {π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K} (hm : 0 < m₁)
    (h : PathHomSpec node ε π) (A : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K) :
    π A ∈ Subgroup.closure (pathGens K node) := by
  haveI : Nontrivial (Fin (m₁ + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hA : A ∈ Subgroup.closure {g : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K |
      ∃ (i j : Fin (m₁ + 1)) (hij : i ≠ j) (c : K),
        g = Matrix.SpecialLinearGroup.transvection hij c} := by
    rw [CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top]; trivial
  have := Subgroup.mem_map_of_mem π hA
  rw [MonoidHom.map_closure] at this
  refine (Subgroup.closure_mono ?_) this
  rintro _ ⟨g, ⟨i, j, hij, c, rfl⟩, rfl⟩
  exact ⟨i, j, hij, (ε i j : K) * c, h.2 i j hij c⟩


theorem symmetrizer_offdiag (τ : Tag) {i j : Fin τ.rank} (h : i ≠ j) : τ.symmetrizer i j = 0 := by
  cases τ <;> simp only [Tag.symmetrizer] <;>
    first | exact Matrix.diagonal_apply_ne _ h | exact Matrix.one_apply_ne h

theorem symmetrizedCartan_eq_zero {τ : Tag} {i j : Fin τ.rank} (h : τ.cartan i j = 0) :
    τ.symmetrizedCartan i j = 0 := by
  unfold Tag.symmetrizedCartan
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [h, mul_zero]
  · intro k _ hk; rw [symmetrizer_offdiag τ (Ne.symm hk), zero_mul]
  · simp

theorem iform_pathRoot_eq_zero (node₁ : Fin m₁ → Fin τ.rank) (node₂ : Fin m₂ → Fin τ.rank)
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) (i k : Fin (m₁ + 1)) (i' k' : Fin (m₂ + 1)) :
    iform (τ := τ) (pathRoot node₁ i k) (pathRoot node₂ i' k') = 0 := by
  unfold iform
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : a ∈ pathSet node₁
  · by_cases hb : b ∈ pathSet node₂
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      rw [symmetrizedCartan_eq_zero (horth x y)]; simp
    · rw [pathRoot_apply_of_notMem node₂ i' k' hb]; simp
  · rw [pathRoot_apply_of_notMem node₁ i k ha]; simp


theorem cartan_diag (τ : Tag) (i : Fin τ.rank) : τ.cartan i i = 2 := by
  revert i
  cases τ <;> decide

theorem pathSet_disjoint (node₁ : Fin m₁ → Fin τ.rank) (node₂ : Fin m₂ → Fin τ.rank)
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) {j : Fin τ.rank} (h₁ : j ∈ pathSet node₁)
    (h₂ : j ∈ pathSet node₂) : False := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have := horth a b
  rw [hb, cartan_diag] at this
  omega

theorem pathRoot_ne_zero_of_root {node : Fin m₁ → Fin τ.rank} {α : Fin τ.rank → ℤ}
    (hα : IsRoot τ α) (hs : ∀ j, j ∉ pathSet node → α j = 0) : ∃ a, α (node a) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hα.ne_zero
  funext j
  by_cases hj : j ∈ pathSet node
  · obtain ⟨a, rfl⟩ := hj; exact hcon a
  · exact hs j hj

theorem not_isRoot_add_orth {node₁ : Fin m₁ → Fin τ.rank} {node₂ : Fin m₂ → Fin τ.rank}
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) (horth' : ∀ a b, τ.cartan (node₂ b) (node₁ a) = 0)
    (hR : PathRoots2OK τ node₁ node₂) {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β)
    (hα₁ : ∀ j, j ∉ pathSet node₁ → α j = 0) (hβ₂ : ∀ j, j ∉ pathSet node₂ → β j = 0) :
    ¬ IsRoot τ (α + β) := by
  intro hr
  have hsum : ∀ j, j ∉ pathSet node₁ ∪ pathSet node₂ → (α + β) j = 0 := by
    intro j hj
    rw [Set.mem_union, not_or] at hj
    simp [hα₁ j hj.1, hβ₂ j hj.2]
  rcases hR _ hr hsum with ⟨i, k, -, he⟩ | ⟨i, k, -, he⟩
  · obtain ⟨b, hb⟩ := pathRoot_ne_zero_of_root hβ hβ₂
    have h1 : (α + β) (node₂ b) = 0 := by
      rw [he]
      exact pathRoot_apply_of_notMem node₁ i k (fun h => pathSet_disjoint node₁ node₂ horth h ⟨b, rfl⟩)
    have h2 : α (node₂ b) = 0 :=
      hα₁ _ (fun h => pathSet_disjoint node₁ node₂ horth h ⟨b, rfl⟩)
    simp [h2] at h1
    exact hb h1
  · obtain ⟨a, ha⟩ := pathRoot_ne_zero_of_root hα hα₁
    have h1 : (α + β) (node₁ a) = 0 := by
      rw [he]
      exact pathRoot_apply_of_notMem node₂ i k (fun h => pathSet_disjoint node₁ node₂ horth ⟨a, rfl⟩ h)
    have h2 : β (node₁ a) = 0 :=
      hβ₂ _ (fun h => pathSet_disjoint node₁ node₂ horth ⟨a, rfl⟩ h)
    simp [h2] at h1
    exact ha h1

theorem pathGens_commute {node₁ : Fin m₁ → Fin τ.rank} {node₂ : Fin m₂ → Fin τ.rank}
    (hp₁ : IsPath τ m₁ node₁) (hp₂ : IsPath τ m₂ node₂)
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) (horth' : ∀ a b, τ.cartan (node₂ b) (node₁ a) = 0)
    (hR : PathRoots2OK τ node₁ node₂) {x y : ModGL τ K} (hx : x ∈ pathGens K node₁)
    (hy : y ∈ pathGens K node₂) : x * y = y * x := by
  obtain ⟨i, k, hik, c, rfl⟩ := hx
  obtain ⟨i', k', hik', d, rfl⟩ := hy
  exact pinnedX_commute_of_iform_eq_zero K (pathRoot_isRoot hp₁ hik) (pathRoot_isRoot hp₂ hik')
    (iform_pathRoot_eq_zero node₁ node₂ horth i k i' k')
    (not_isRoot_add_orth horth horth' hR (pathRoot_isRoot hp₁ hik) (pathRoot_isRoot hp₂ hik')
      (fun j hj => pathRoot_apply_of_notMem node₁ i k hj)
      (fun j hj => pathRoot_apply_of_notMem node₂ i' k' hj)) c d


theorem closure_commute_of_gens {G : Type*} [Group G] {S T : Set G}
    (h : ∀ x ∈ S, ∀ y ∈ T, x * y = y * x) {a b : G} (ha : a ∈ Subgroup.closure S)
    (hb : b ∈ Subgroup.closure T) : a * b = b * a := by
  have h1 : ∀ x ∈ S, Subgroup.closure T ≤ Subgroup.centralizer {x} := by
    intro x hx
    rw [Subgroup.closure_le]
    intro y hy
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact h _ hx y hy
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure T : Set G) := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro g hg
    have := h1 x hx hg
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this x rfl).symm
  have := (Subgroup.mem_centralizer_iff.1 (h2 ha)) b hb
  exact this.symm


theorem parabolicLevi_mono {J J' : Set (Fin τ.rank)} (h : J ⊆ J') :
    parabolicLevi τ K J ≤ parabolicLevi τ K J' :=
  sup_le_sup_left (Subgroup.closure_mono fun g hg => by
    obtain ⟨j, hj, c, hg⟩ := hg
    exact ⟨j, h hj, c, hg⟩) _

section Two

variable {node₁ : Fin m₁ → Fin τ.rank} {node₂ : Fin m₂ → Fin τ.rank}
  {ε₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ} {ε₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℤ}
  {π₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K}
  {π₂ : Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →* ModGL τ K}

theorem path_cover2_lower (hR : PathRoots2OK τ node₁ node₂) (h₁ : PathHomSpec node₁ ε₁ π₁)
    (h₂ : PathHomSpec node₂ ε₂ π₂)
    (π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K) (hπ : ∀ A₁ A₂, π (A₁, A₂) = π₁ A₁ * π₂ A₂)
    {v : ModGL τ K} (hv : v ∈ negLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂)) :
    ∃ L : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K,
      LowerUni (L.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
      LowerUni (L.2 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) K) ∧ π L = v := by
  have hle : negLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂) ≤
      ((LoSub (m₁ + 1) K).prod (LoSub (m₂ + 1) K)).map π := by
    unfold negLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨hr, hpos⟩ := hα
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hpos
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rcases hR (-α) hr' (fun j hj => hsupp j hj) with ⟨i, k, hik, hik'⟩ | ⟨i, k, hik, hik'⟩
    · have hh' : 0 < height (pathRoot node₁ i k) := by rw [← hik']; exact hh
      have hlt : i < k := (height_pathRoot_pos node₁).1 hh'
      have hα : α = pathRoot node₁ k i := by rw [pathRoot_neg node₁ hik, ← hik']; simp
      rw [hα]
      refine ⟨(Matrix.SpecialLinearGroup.transvection (ne_of_gt hlt) ((ε₁ k i : K) * c), 1),
        ⟨transvection_mem_LoSub hlt _, Subgroup.one_mem _⟩, ?_⟩
      show π _ = _
      rw [hπ, map_one, mul_one, h₁.2 k i (ne_of_gt hlt)]
      congr 1
      rcases h₁.1 k i with e | e <;> simp [e]
    · have hh' : 0 < height (pathRoot node₂ i k) := by rw [← hik']; exact hh
      have hlt : i < k := (height_pathRoot_pos node₂).1 hh'
      have hα : α = pathRoot node₂ k i := by rw [pathRoot_neg node₂ hik, ← hik']; simp
      rw [hα]
      refine ⟨(1, Matrix.SpecialLinearGroup.transvection (ne_of_gt hlt) ((ε₂ k i : K) * c)),
        ⟨Subgroup.one_mem _, transvection_mem_LoSub hlt _⟩, ?_⟩
      show π _ = _
      rw [hπ, map_one, one_mul, h₂.2 k i (ne_of_gt hlt)]
      congr 1
      rcases h₂.1 k i with e | e <;> simp [e]
  obtain ⟨L, hL, hLv⟩ := hle hv
  exact ⟨L, hL.1.1, hL.2.1, hLv⟩

theorem path_cover2_upper (hR : PathRoots2OK τ node₁ node₂) (h₁ : PathHomSpec node₁ ε₁ π₁)
    (h₂ : PathHomSpec node₂ ε₂ π₂)
    (π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K) (hπ : ∀ A₁ A₂, π (A₁, A₂) = π₁ A₁ * π₂ A₂)
    {u : ModGL τ K} (hu : u ∈ parabolicLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂)) :
    ∃ U : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K,
      UpperUni (U.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
      UpperUni (U.2 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) K) ∧ π U = u := by
  have hle : parabolicLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂) ≤
      ((UpSub (m₁ + 1) K).prod (UpSub (m₂ + 1) K)).map π := by
    unfold parabolicLeviUnipotent rootSpan
    refine iSup₂_le fun α hα => ?_
    obtain ⟨⟨hr', hsupp⟩, -, hh⟩ := hα
    unfold rootSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rcases hR α hr' (fun j hj => hsupp j hj) with ⟨i, k, hik, hik'⟩ | ⟨i, k, hik, hik'⟩
    · have hh' : 0 < height (pathRoot node₁ i k) := by rw [← hik']; exact hh
      have hlt : i < k := (height_pathRoot_pos node₁).1 hh'
      rw [hik']
      refine ⟨(Matrix.SpecialLinearGroup.transvection (ne_of_lt hlt) ((ε₁ i k : K) * c), 1),
        ⟨transvection_mem_UpSub hlt _, Subgroup.one_mem _⟩, ?_⟩
      show π _ = _
      rw [hπ, map_one, mul_one, h₁.2 i k (ne_of_lt hlt)]
      congr 1
      rcases h₁.1 i k with e | e <;> simp [e]
    · have hh' : 0 < height (pathRoot node₂ i k) := by rw [← hik']; exact hh
      have hlt : i < k := (height_pathRoot_pos node₂).1 hh'
      rw [hik']
      refine ⟨(1, Matrix.SpecialLinearGroup.transvection (ne_of_lt hlt) ((ε₂ i k : K) * c)),
        ⟨Subgroup.one_mem _, transvection_mem_UpSub hlt _⟩, ?_⟩
      show π _ = _
      rw [hπ, map_one, one_mul, h₂.2 i k (ne_of_lt hlt)]
      congr 1
      rcases h₂.1 i k with e | e <;> simp [e]
  obtain ⟨L, hL, hLv⟩ := hle hu
  exact ⟨L, hL.1.1, hL.2.1, hLv⟩

theorem levi_unip_factor_two [Finite K] (hK : 4 ≤ Nat.card K) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp₁ : IsPath τ m₁ node₁) (hp₂ : IsPath τ m₂ node₂)
    (horth : ∀ a b, τ.cartan (node₁ a) (node₂ b) = 0) (horth' : ∀ a b, τ.cartan (node₂ b) (node₁ a) = 0)
    (hR : PathRoots2OK τ node₁ node₂) (h₁ : PathHomSpec node₁ ε₁ π₁) (h₂ : PathHomSpec node₂ ε₂ π₂)
    (hT : ∀ d₁ d₂ : Kˣ, ∃ b : Fin τ.rank → Kˣ, rootDiagUnit τ b ∈ torusGroup τ K ∧
      b (node₁ ⟨0, hm₁⟩) = d₁ ∧ b (node₂ ⟨0, hm₂⟩) = d₂ ∧
      (∀ a : Fin m₁, a ≠ ⟨0, hm₁⟩ → b (node₁ a) = 1) ∧ (∀ a : Fin m₂, a ≠ ⟨0, hm₂⟩ → b (node₂ a) = 1))
    {v u : ModGL τ K} (hv : v ∈ negLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂))
    (hu : u ∈ parabolicLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂)) :
    ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K (pathSet node₁ ∪ pathSet node₂) ∧
      n ∈ parabolicLevi τ K (pathSet node₁ ∪ pathSet node₂) ∧
      (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
      v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  have hcomm : ∀ A₁ A₂, Commute (π₁ A₁) (π₂ A₂) := fun A₁ A₂ =>
    closure_commute_of_gens (fun x hx y hy => pathGens_commute hp₁ hp₂ horth horth' hR hx hy)
      (path_range_le_closure hm₁ h₁ A₁) (path_range_le_closure hm₂ h₂ A₂)
  let π := MonoidHom.noncommCoprod π₁ π₂ hcomm
  have hπ : ∀ A₁ A₂, π (A₁, A₂) = π₁ A₁ * π₂ A₂ := fun A₁ A₂ =>
    MonoidHom.noncommCoprod_apply _ _ _ _
  have hJ₁ : pathSet node₁ ⊆ pathSet node₁ ∪ pathSet node₂ := Set.subset_union_left
  have hJ₂ : pathSet node₂ ⊆ pathSet node₁ ∪ pathSet node₂ := Set.subset_union_right
  refine levi_transport2 (parabolicLevi τ K (pathSet node₁ ∪ pathSet node₂))
    (fun b => ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0) (by omega) (by omega) hK π
    ?_ ?_ ?_
    (V := {v | v ∈ negLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂)})
    (W := {u | u ∈ parabolicLeviUnipotent τ K (pathSet node₁ ∪ pathSet node₂)})
    (fun v hv => ?_) (fun u hu => ?_) hv hu
  · rintro ⟨A₁, A₂⟩
    show π (A₁, A₂) ∈ _
    rw [hπ]
    exact mul_mem (parabolicLevi_mono hJ₁ (path_hom_mem_levi hp₁ h₁ A₁))
      (parabolicLevi_mono hJ₂ (path_hom_mem_levi hp₂ h₂ A₂))
  · intro B₁ B₂ hB₁ hB₂
    obtain ⟨k₁, hk₁⟩ := sl_pow_char_eq_one (by omega) hB₁
    obtain ⟨k₂, hk₂⟩ := sl_pow_char_eq_one (by omega) hB₂
    refine unit_sub_one_nilpotent (K := K) (π (B₁, B₂)) (k := k₁ + k₂) ?_
    rw [← map_pow]
    have : (B₁, B₂) ^ (ringChar K ^ (k₁ + k₂)) = 1 := by
      refine Prod.ext ?_ ?_
      · show B₁ ^ (ringChar K ^ (k₁ + k₂)) = 1
        rw [pow_add, pow_mul, hk₁, one_pow]
      · show B₂ ^ (ringChar K ^ (k₁ + k₂)) = 1
        rw [pow_add, mul_comm, pow_mul, hk₂, one_pow]
    rw [this, map_one]
  · intro d₁ d₂
    obtain ⟨b, hbT, hb₁, hb₂, hb₃, hb₄⟩ := hT d₁ d₂
    refine ⟨rootDiagUnit τ b, le_sup_left (b := Subgroup.closure _) hbT, ?_⟩
    rintro ⟨A₁, A₂⟩ ⟨S₁, S₂⟩ hS₁ hS₂
    show π (S₁, S₂) = _
    rw [hπ]
    show _ = rootDiagUnit τ b * π (A₁, A₂) * _
    rw [hπ, path_torus hp₁ h₁ hm₁ (by omega) d₁ b hb₁ hb₃ A₁ S₁ hS₁,
      path_torus hp₂ h₂ hm₂ (by omega) d₂ b hb₂ hb₄ A₂ S₂ hS₂]
    group
  · obtain ⟨L, hL1, hL2, hLv⟩ := path_cover2_lower hR h₁ h₂ π hπ hv
    exact ⟨L, hL1, hL2, hLv⟩
  · obtain ⟨L, hL1, hL2, hLv⟩ := path_cover2_upper hR h₁ h₂ π hπ hu
    exact ⟨L, hL1, hL2, hLv⟩

end Two

end CFSG.LeanEval.Ore.ExcSmall
