module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinBlockCom

/-!
# The block containing the graph-automorphism plane (node `om_lf_spinsign_special`)

Two commuting copies `R₁ = f₁(SL₂)`, `R₂ = f₂(SL₂)` that an automorphism either preserves or
interchanges.  One slot covers `f₁(u)` using the composite automorphism `φ²` in the swap case.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A
open scoped MatrixGroups

/-- an injective endomorphism of a finite group is an automorphism -/
theorem exists_aut_of_inj {A : Type*} [Group A] [Finite A] (ψ : A →* A)
    (hψ : Function.Injective ψ) : ∃ β : MulAut A, ∀ x, β x = ψ x :=
  ⟨MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.1 hψ), fun _ => rfl⟩

theorem exists_aut_of_comm {G K : Type} [Group G] [Field K] [Finite K] (f₁ : SL(2, K) →* G)
    (hf₁ : Function.Injective f₁) (Φ : G →* G) (hΦ : Function.Injective Φ)
    (hex : ∀ N : SL(2, K), ∃ N' : SL(2, K), f₁ N' = Φ (f₁ N)) :
    ∃ β : MulAut SL(2, K), ∀ N, f₁ (β N) = Φ (f₁ N) := by
  choose ψ hψ using hex
  have hmul : ∀ N N', ψ (N * N') = ψ N * ψ N' := fun N N' => by
    apply hf₁
    rw [map_mul, hψ, hψ, hψ, map_mul, map_mul]
  have hinj : Function.Injective (MonoidHom.mk' ψ hmul) := fun N N' h => by
    have : f₁ (ψ N) = f₁ (ψ N') := congrArg f₁ h
    rw [hψ, hψ] at this
    exact hf₁ (hΦ this)
  obtain ⟨β, hβ⟩ := exists_aut_of_inj (MonoidHom.mk' ψ hmul) hinj
  exact ⟨β, fun N => by rw [hβ]; exact hψ N⟩

theorem special_block_cover {G K : Type} [Group G] [Field K] [Finite K] {M : ℕ}
    (hM : AutCover SL(2, K) M) (f₁ f₂ : SL(2, K) →* G) (hf₁ : Function.Injective f₁)
    (hc : ∀ x ∈ f₁.range, ∀ y ∈ f₂.range, Commute x y)
    (φ : Fin M → MulAut G)
    (hty : ∀ i, ((∀ x ∈ f₁.range, φ i x ∈ f₁.range) ∧ (∀ x ∈ f₂.range, φ i x ∈ f₂.range)) ∨
      ((∀ x ∈ f₁.range, φ i x ∈ f₂.range) ∧ (∀ x ∈ f₂.range, φ i x ∈ f₁.range))) :
    ∃ a : Fin M → G, (∀ i, a i ∈ f₁.range) ∧
      CoverSet (f₁.range : Set G) ((f₁.range ⊔ f₂.range : Subgroup G) : Set G)
        (fun i => φ i * MulAut.conj (a i)) := by
  classical
  have slot : ∀ i, ∃ β : MulAut SL(2, K),
      (∀ N, f₁ (β N) = φ i (f₁ N)) ∨
      (∀ N, φ i (f₁ N) ∈ f₂.range ∧ f₁ (β N) = φ i (φ i (f₁ N))) := by
    intro i
    rcases hty i with ⟨hs, -⟩ | ⟨h1, h2⟩
    · obtain ⟨β, hβ⟩ := exists_aut_of_comm f₁ hf₁ (φ i).toMonoidHom (φ i).injective
        (fun N => by obtain ⟨N', hN'⟩ := hs (f₁ N) ⟨N, rfl⟩; exact ⟨N', hN'⟩)
      exact ⟨β, Or.inl hβ⟩
    · obtain ⟨β, hβ⟩ := exists_aut_of_comm f₁ hf₁ ((φ i).toMonoidHom.comp (φ i).toMonoidHom)
        ((φ i).injective.comp (φ i).injective)
        (fun N => by obtain ⟨N', hN'⟩ := h2 _ (h1 (f₁ N) ⟨N, rfl⟩); exact ⟨N', hN'⟩)
      exact ⟨β, Or.inr fun N => ⟨h1 _ ⟨N, rfl⟩, hβ N⟩⟩
  choose β hβ using slot
  obtain ⟨ã, hã⟩ := hM β
  refine ⟨fun i => f₁ (ã i), fun i => ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := hã u
  -- one slot
  have one : ∀ i, ∃ X ∈ ((f₁.range ⊔ f₂.range : Subgroup G) : Set G),
      twComm (φ i * MulAut.conj (f₁ (ã i))) X = f₁ (twComm (β i * MulAut.conj (ã i)) (x i)) := by
    intro i
    rcases hβ i with hs | hsw
    · refine ⟨f₁ (x i), Subgroup.mem_sup_left ⟨_, rfl⟩, ?_⟩
      show (f₁ (x i))⁻¹ * φ i (f₁ (ã i) * f₁ (x i) * (f₁ (ã i))⁻¹) =
        f₁ ((x i)⁻¹ * β i (ã i * x i * (ã i)⁻¹))
      rw [map_mul f₁, map_inv f₁, hs, map_mul f₁, map_mul f₁, map_inv f₁]
    · set W : G := f₁ (ã i * x i * (ã i)⁻¹) with hW
      set Y : G := φ i W with hY
      have hyR : Y ∈ f₂.range := (hsw _).1
      refine ⟨f₁ (x i) * Y, Subgroup.mul_mem_sup ⟨_, rfl⟩ hyR, ?_⟩
      have c1 : Commute (f₁ (ã i)) Y := hc _ ⟨_, rfl⟩ _ hyR
      have c2 : Commute (f₁ (x i)) Y := hc _ ⟨_, rfl⟩ _ hyR
      have hWe : W = f₁ (ã i) * f₁ (x i) * (f₁ (ã i))⁻¹ := by
        rw [hW, map_mul, map_mul, map_inv]
      have hconj : f₁ (ã i) * Y * (f₁ (ã i))⁻¹ = Y := by rw [c1.eq, mul_inv_cancel_right]
      have e1 : f₁ (ã i) * (f₁ (x i) * Y) * (f₁ (ã i))⁻¹ = W * Y := by
        have h0 : f₁ (ã i) * (f₁ (x i) * Y) * (f₁ (ã i))⁻¹ =
            (f₁ (ã i) * f₁ (x i) * (f₁ (ã i))⁻¹) * (f₁ (ã i) * Y * (f₁ (ã i))⁻¹) := by group
        rw [h0, hconj, hWe]
      have c3 : (f₁ (x i))⁻¹ * Y = Y * (f₁ (x i))⁻¹ := c2.inv_left.eq
      show (f₁ (x i) * Y)⁻¹ * φ i (f₁ (ã i) * (f₁ (x i) * Y) * (f₁ (ã i))⁻¹) =
        f₁ ((x i)⁻¹ * β i (ã i * x i * (ã i)⁻¹))
      rw [e1, map_mul, map_mul f₁, map_inv f₁, (hsw _).2]
      calc (f₁ (x i) * Y)⁻¹ * (φ i W * φ i Y)
          = (f₁ (x i) * Y)⁻¹ * (Y * φ i Y) := by rw [hY]
        _ = Y⁻¹ * ((f₁ (x i))⁻¹ * Y) * φ i Y := by simp only [mul_inv_rev, mul_assoc]
        _ = (f₁ (x i))⁻¹ * φ i Y := by rw [c3]; simp [mul_assoc]
        _ = (f₁ (x i))⁻¹ * φ i (φ i W) := by rw [hY]
  choose X hXmem hX using one
  refine ⟨X, hXmem, ?_⟩
  rw [hx]
  simp only [prodFin, map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact (hX i).symm

end NikolovSegal.Quasisimple.LargeField.O


namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A
open scoped MatrixGroups

theorem commute_sup {G : Type*} [Group G] (A₁ A₂ B₁ B₂ : Subgroup G)
    (h : ∀ x, x ∈ A₁ ∨ x ∈ A₂ → ∀ y, y ∈ B₁ ∨ y ∈ B₂ → Commute x y) :
    ∀ x ∈ A₁ ⊔ A₂, ∀ y ∈ B₁ ⊔ B₂, Commute x y := by
  intro x hx y hy
  have h1 : ∀ y, (y ∈ B₁ ∨ y ∈ B₂) → ∀ x ∈ A₁ ⊔ A₂, Commute x y := by
    intro y hy0
    have hle : A₁ ⊔ A₂ ≤ Subgroup.centralizer ({y} : Set G) := by
      refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact (h x (Or.inl hx) y hy0).symm.eq
      · rw [Subgroup.mem_centralizer_iff]
        intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact (h x (Or.inr hx) y hy0).symm.eq
    intro x hx
    have := hle hx
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this y rfl).symm
  have hle : B₁ ⊔ B₂ ≤ Subgroup.centralizer ({x} : Set G) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
      exact (h1 y (Or.inl hy) x hx).eq
    · rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
      exact (h1 y (Or.inr hy) x hx).eq
  have := hle hy
  rw [Subgroup.mem_centralizer_iff] at this
  exact this x rfl

theorem stable_sup {G : Type*} [Group G] (φ : MulAut G) (R₁ R₂ : Subgroup G)
    (h : ((∀ x ∈ R₁, φ x ∈ R₁) ∧ (∀ x ∈ R₂, φ x ∈ R₂)) ∨
      ((∀ x ∈ R₁, φ x ∈ R₂) ∧ (∀ x ∈ R₂, φ x ∈ R₁))) :
    ∀ x ∈ R₁ ⊔ R₂, φ x ∈ R₁ ⊔ R₂ := by
  have hle : R₁ ⊔ R₂ ≤ (R₁ ⊔ R₂).comap φ.toMonoidHom := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Subgroup.mem_sup_left (h1 x hx)
      · exact Subgroup.mem_sup_right (h1 x hx)
    · rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact Subgroup.mem_sup_right (h2 x hx)
      · exact Subgroup.mem_sup_left (h2 x hx)
  intro x hx
  exact hle hx

theorem blocks_special_cover {G K : Type} [Group G] [Field K] [Finite K] {M : ℕ}
    (hM : AutCover SL(2, K) M) {r : ℕ} (g₁ g₂ : Fin r → (SL(2, K) →* G))
    (hinj : ∀ l, Function.Injective (g₁ l))
    (hcom : ∀ l, ∀ x ∈ (g₁ l).range, ∀ y ∈ (g₂ l).range, Commute x y)
    (hdis : ∀ k l, k ≠ l → ∀ x ∈ (g₁ k).range ⊔ (g₂ k).range, ∀ y ∈ (g₁ l).range ⊔ (g₂ l).range,
      Commute x y)
    (φ : Fin M → MulAut G)
    (hty : ∀ i l, ((∀ x ∈ (g₁ l).range, φ i x ∈ (g₁ l).range) ∧
        (∀ x ∈ (g₂ l).range, φ i x ∈ (g₂ l).range)) ∨
      ((∀ x ∈ (g₁ l).range, φ i x ∈ (g₂ l).range) ∧ (∀ x ∈ (g₂ l).range, φ i x ∈ (g₁ l).range))) :
    ∃ a : Fin M → G, ∀ u : Fin r → SL(2, K), ∃ x : Fin M → G,
      prodFin (fun l => g₁ l (u l)) = prodFin fun i => twComm (φ i * MulAut.conj (a i)) (x i) := by
  classical
  have hcov := fun l => special_block_cover hM (g₁ l) (g₂ l) (hinj l) (hcom l) φ (fun i => hty i l)
  choose a ha hcv using hcov
  obtain ⟨a', ha', hcs⟩ := coverSet_blocks φ (fun l => (g₁ l).range ⊔ (g₂ l).range)
    (fun l => ((g₁ l).range : Set G)) hdis
    (fun i l x hx => stable_sup (φ i) _ _ (hty i l) x hx)
    (fun l => ⟨a l, fun i => Subgroup.mem_sup_left (ha l i), hcv l⟩)
  refine ⟨a', fun u => ?_⟩
  obtain ⟨x, -, hx⟩ := hcs _ ⟨fun l => g₁ l (u l), fun l => ⟨u l, rfl⟩, rfl⟩
  exact ⟨x, hx⟩

end NikolovSegal.Quasisimple.LargeField.O
