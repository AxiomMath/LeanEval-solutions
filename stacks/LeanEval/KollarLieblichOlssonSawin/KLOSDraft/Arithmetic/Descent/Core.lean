module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: the group-theoretic core of `neron_torsion_descent`
(Step 5 of `blueprint/B-descent.md` §2.)

`G` plays the role of `𝒥(U_Ω)`, `B` of `B(Ω)`, `E` of `𝒥_b(Ω)`; `G₁, B₁, E₁` are the
`k₁`-rational parts, `τ : B → G` the trace map, `σ : G → E` the specialization at `b`.
-/

@[expose] public noncomputable section

namespace KLOS.Descent

theorem torsion_core {G B E : Type*} [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]
    (G₁ : AddSubgroup G) (B₁ : AddSubgroup B) (E₁ : AddSubgroup E) (τ : B →+ G) (σ : G →+ E)
    -- `𝒥(U_Ω) = τ B(Ω) + 𝒥(U_{k₁})` (LNT (b))
    (h1 : ∀ s : G, ∃ (a : B) (g : G), g ∈ G₁ ∧ s = τ a + g)
    -- specialization preserves rationality
    (h2 : ∀ g ∈ G₁, σ g ∈ E₁)
    (h3 : ∀ b ∈ B₁, τ b ∈ G₁)
    -- the norm lemma D1 for `ρ = σ ∘ τ`
    (h4 : ∀ a : B, σ (τ a) ∈ E₁ → ∃ n : ℕ, 0 < n ∧ ∃ a₁ ∈ B₁, σ (τ a₁) = n • σ (τ a))
    -- finite kernel of `ρ` (D2)
    (h5 : ∀ a : B, σ (τ a) = 0 → IsOfFinAddOrder a)
    -- Néron over `k₁` (D4)
    (h6 : ∀ g ∈ G₁, σ g = 0 → IsOfFinAddOrder g) :
    ∀ s : G, σ s = 0 → IsOfFinAddOrder s := by
  intro s hs
  obtain ⟨a, g, hg, rfl⟩ := h1 s
  rw [map_add] at hs
  have hE : σ (τ a) ∈ E₁ := by
    have : σ (τ a) = -σ g := eq_neg_of_add_eq_zero_left hs
    rw [this]; exact E₁.neg_mem (h2 g hg)
  obtain ⟨n, hn, a₁, ha₁, hρ⟩ := h4 a hE
  have hg' : n • g + τ a₁ ∈ G₁ := G₁.add_mem (G₁.nsmul_mem hg n) (h3 a₁ ha₁)
  have hσg' : σ (n • g + τ a₁) = 0 := by
    have : σ (τ a) = -σ g := eq_neg_of_add_eq_zero_left hs
    rw [map_add, map_nsmul, hρ, this, smul_neg]; simp
  obtain ⟨m, hm, hmg⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h6 _ hg' hσg')
  have h7 : (m * n) • g = -(m • τ a₁) := by
    have : m • n • g + m • τ a₁ = 0 := by rw [← smul_add]; exact hmg
    rw [mul_smul]; exact eq_neg_of_add_eq_zero_left this
  have key : (m * n) • (τ a + g) = τ ((m * n) • a - m • a₁) := by
    rw [smul_add, h7, map_sub, map_nsmul, map_nsmul]; abel
  have hz : σ (τ ((m * n) • a - m • a₁)) = 0 := by
    rw [← key, map_nsmul, map_add, hs, smul_zero]
  obtain ⟨c, hc, hcz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h5 _ hz)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c * (m * n), Nat.mul_pos hc (Nat.mul_pos hm hn), ?_⟩
  rw [mul_smul, key, ← map_nsmul, hcz, map_zero]

/-- Multiplicative form of `torsion_core`. -/
theorem torsion_core_mul {G B E : Type*} [CommGroup G] [CommGroup B] [CommGroup E]
    (G₁ : Subgroup G) (B₁ : Subgroup B) (E₁ : Subgroup E) (τ : B →* G) (σ : G →* E)
    (h1 : ∀ s : G, ∃ (a : B) (g : G), g ∈ G₁ ∧ s = τ a * g)
    (h2 : ∀ g ∈ G₁, σ g ∈ E₁)
    (h3 : ∀ b ∈ B₁, τ b ∈ G₁)
    (h4 : ∀ a : B, σ (τ a) ∈ E₁ → ∃ n : ℕ, 0 < n ∧ ∃ a₁ ∈ B₁, σ (τ a₁) = σ (τ a) ^ n)
    (h5 : ∀ a : B, σ (τ a) = 1 → IsOfFinOrder a)
    (h6 : ∀ g ∈ G₁, σ g = 1 → IsOfFinOrder g) :
    ∀ s : G, σ s = 1 → IsOfFinOrder s := by
  intro s hs
  have := torsion_core (Subgroup.toAddSubgroup G₁) (Subgroup.toAddSubgroup B₁)
    (Subgroup.toAddSubgroup E₁) (MonoidHom.toAdditive τ) (MonoidHom.toAdditive σ)
    (fun s => by
      obtain ⟨a, g, hg, e⟩ := h1 (Additive.toMul s)
      exact ⟨Additive.ofMul a, Additive.ofMul g, hg, e⟩)
    (fun g hg => h2 (Additive.toMul g) hg)
    (fun b hb => h3 (Additive.toMul b) hb)
    (fun a ha => by
      obtain ⟨n, hn, a₁, ha₁, e⟩ := h4 (Additive.toMul a) ha
      exact ⟨n, hn, Additive.ofMul a₁, ha₁, e⟩)
    (fun a ha => by
      have := h5 (Additive.toMul a) ha
      rwa [← isOfFinAddOrder_ofMul_iff] at this)
    (fun g hg hg1 => by
      have := h6 (Additive.toMul g) hg hg1
      rwa [← isOfFinAddOrder_ofMul_iff] at this)
    (Additive.ofMul s) hs
  rwa [isOfFinAddOrder_ofMul_iff] at this

end KLOS.Descent

end
