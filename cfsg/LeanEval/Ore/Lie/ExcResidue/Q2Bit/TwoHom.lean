module

public import LeanEval.Ore.Lie.ExcSmall.LeviTwo

/-!
# Product Levi hom `SL_{m₁+1}(K) × SL_{m₂+1}(K) →* ModGL τ K` along two orthogonal paths
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m₁ m₂ : ℕ}

/-- The product Levi hom is `π₁ A₁ * π₂ A₂` for path homs on the two components. -/
@[expose] def TwoHomSpec (n₁ : Fin m₁ → Fin τ.rank) (n₂ : Fin m₂ → Fin τ.rank)
    (π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K) : Prop :=
  ∃ (ε₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ) (ε₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℤ)
    (π₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K)
    (π₂ : Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →* ModGL τ K),
    PathHomSpec n₁ ε₁ π₁ ∧ PathHomSpec n₂ ε₂ π₂ ∧ ∀ A₁ A₂, π (A₁, A₂) = π₁ A₁ * π₂ A₂

variable {n₁ : Fin m₁ → Fin τ.rank} {n₂ : Fin m₂ → Fin τ.rank}

theorem exists_twoHom (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ m₂ n₂)
    (horth : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0) (horth' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0)
    (hR : PathRoots2OK τ n₁ n₂)
    {ε₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℤ} {ε₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K →* ModGL τ K}
    {π₂ : Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →* ModGL τ K}
    (h₁ : PathHomSpec n₁ ε₁ π₁) (h₂ : PathHomSpec n₂ ε₂ π₂) :
    ∃ π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K, TwoHomSpec n₁ n₂ π := by
  have hcomm : ∀ A₁ A₂, Commute (π₁ A₁) (π₂ A₂) := fun A₁ A₂ =>
    closure_commute_of_gens (fun x hx y hy => pathGens_commute hp₁ hp₂ horth horth' hR hx hy)
      (path_range_le_closure hm₁ h₁ A₁) (path_range_le_closure hm₂ h₂ A₂)
  exact ⟨MonoidHom.noncommCoprod π₁ π₂ hcomm, ε₁, ε₂, π₁, π₂, h₁, h₂, fun A₁ A₂ =>
    MonoidHom.noncommCoprod_apply _ _ _ _⟩

theorem twoHom_levi (hp₁ : IsPath τ m₁ n₁) (hp₂ : IsPath τ m₂ n₂)
    {π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K} (h : TwoHomSpec n₁ n₂ π) (A) :
    π A ∈ parabolicLevi τ K (pathSet n₁ ∪ pathSet n₂) := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  obtain ⟨A₁, A₂⟩ := A
  rw [hπ]
  exact mul_mem (parabolicLevi_mono Set.subset_union_left (path_hom_mem_levi hp₁ h₁ A₁))
    (parabolicLevi_mono Set.subset_union_right (path_hom_mem_levi hp₂ h₂ A₂))

/-- lower/upper unipotent covers of the Levi unipotent radicals-of-Borel. -/
theorem twoHom_cover_lower (hR : PathRoots2OK τ n₁ n₂)
    {π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K} (h : TwoHomSpec n₁ n₂ π) {v : ModGL τ K}
    (hv : v ∈ negLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂)) :
    ∃ L : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K,
      LowerUni (L.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
      LowerUni (L.2 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) K) ∧ π L = v := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  exact path_cover2_lower hR h₁ h₂ π hπ hv

theorem twoHom_cover_upper (hR : PathRoots2OK τ n₁ n₂)
    {π : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K →*
      ModGL τ K} (h : TwoHomSpec n₁ n₂ π) {u : ModGL τ K}
    (hu : u ∈ parabolicLeviUnipotent τ K (pathSet n₁ ∪ pathSet n₂)) :
    ∃ U : Matrix.SpecialLinearGroup (Fin (m₁ + 1)) K × Matrix.SpecialLinearGroup (Fin (m₂ + 1)) K,
      UpperUni (U.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) K) ∧
      UpperUni (U.2 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) K) ∧ π U = u := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  exact path_cover2_upper hR h₁ h₂ π hπ hu

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
