module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs

/-!
# Utilities for twisted-commutator covers (`CoverSet`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Pointwise

universe u v
variable {G : Type u} [Group G]

/-- Every `g ∈ S` is a product `∏ᵢ [xᵢ, βᵢ]` with all `xᵢ ∈ X`. -/
@[reducible, expose] def CoverSet (S X : Set G) {L : ℕ} (β : Fin L → MulAut G) : Prop :=
  ∀ g ∈ S, ∃ x : Fin L → G, (∀ i, x i ∈ X) ∧ g = prodFin fun i => twComm (β i) (x i)

theorem prodFin_append {L₁ L₂ : ℕ} (f : Fin L₁ → G) (g : Fin L₂ → G) :
    prodFin (Fin.append f g) = prodFin f * prodFin g := by
  simp [prodFin, List.ofFn_fin_append]

theorem CoverSet.mono {S S' X X' : Set G} {L : ℕ} {β : Fin L → MulAut G}
    (h : CoverSet S X β) (hS : S' ⊆ S) (hX : X ⊆ X') : CoverSet S' X' β := by
  intro g hg
  obtain ⟨x, hx, e⟩ := h g (hS hg)
  exact ⟨x, fun i => hX (hx i), e⟩

theorem CoverSet.mul {S₁ S₂ X : Set G} {L₁ L₂ : ℕ} {β₁ : Fin L₁ → MulAut G}
    {β₂ : Fin L₂ → MulAut G} (h₁ : CoverSet S₁ X β₁) (h₂ : CoverSet S₂ X β₂) :
    CoverSet (S₁ * S₂) X (Fin.append β₁ β₂) := by
  rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  obtain ⟨x₁, hx₁, e₁⟩ := h₁ g₁ hg₁
  obtain ⟨x₂, hx₂, e₂⟩ := h₂ g₂ hg₂
  refine ⟨Fin.append x₁ x₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hx₁ j
    · simpa using hx₂ j
  · rw [e₁, e₂]
    change prodFin _ * prodFin _ = _
    rw [← prodFin_append]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Padding: extra automorphisms are not used (`x = 1`). -/
theorem CoverSet.pad {S X : Set G} {L₁ : ℕ} {β₁ : Fin L₁ → MulAut G} (h : CoverSet S X β₁)
    (hX : (1 : G) ∈ X) {L₂ : ℕ} (β₂ : Fin L₂ → MulAut G) : CoverSet S X (Fin.append β₁ β₂) := by
  intro g hg
  obtain ⟨x, hx, e⟩ := h g hg
  refine ⟨Fin.append x (fun _ => 1), fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hx j
    · simpa using hX
  · have : (fun i => twComm (Fin.append β₁ β₂ i) (Fin.append x (fun _ => (1 : G)) i)) =
        Fin.append (fun i => twComm (β₁ i) (x i)) (fun j => (1 : G)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [twComm]
    rw [this, prodFin_append, e]
    simp [prodFin]

theorem CoverSet.pad_left {S X : Set G} {L₂ : ℕ} {β₂ : Fin L₂ → MulAut G} (h : CoverSet S X β₂)
    (hX : (1 : G) ∈ X) {L₁ : ℕ} (β₁ : Fin L₁ → MulAut G) : CoverSet S X (Fin.append β₁ β₂) := by
  intro g hg
  obtain ⟨x, hx, e⟩ := h g hg
  refine ⟨Fin.append (fun _ => 1) x, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hX
    · simpa using hx j
  · have : (fun i => twComm (Fin.append β₁ β₂ i) (Fin.append (fun _ => (1 : G)) x i)) =
        Fin.append (fun j => (1 : G)) (fun i => twComm (β₂ i) (x i)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [twComm]
    rw [this, prodFin_append, e]
    simp [prodFin]

/-- Transport along a homomorphism intertwining the automorphisms. -/
theorem CoverSet.map {G' : Type v} [Group G'] (φ : G →* G') {S X : Set G} {L : ℕ}
    {β : Fin L → MulAut G} {β' : Fin L → MulAut G'} (h : CoverSet S X β)
    (hcomm : ∀ i x, β' i (φ x) = φ (β i x)) : CoverSet (φ '' S) (φ '' X) β' := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, e⟩ := h g hg
  refine ⟨fun i => φ (x i), fun i => ⟨x i, hx i, rfl⟩, ?_⟩
  rw [e]
  simp only [prodFin, map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp [Function.comp, twComm, hcomm]

/-- Conjugation transport: if `β` covers `S` then `β' = conj w ∘ β ∘ conj w⁻¹` covers `w S w⁻¹`. -/
theorem CoverSet.conj {S X : Set G} {L : ℕ} {β : Fin L → MulAut G} (h : CoverSet S X β)
    (w : G) : CoverSet (MulAut.conj w '' S) (MulAut.conj w '' X)
      (fun i => MulAut.conj w * β i * (MulAut.conj w)⁻¹) := by
  have := h.map (MulAut.conj w).toMonoidHom (β' := fun i => MulAut.conj w * β i * (MulAut.conj w)⁻¹)
    (fun i x => by simp [MulAut.mul_apply, MulAut.conj_apply]; group)
  exact this

theorem prodFin_blocks {K' L : ℕ} (f : Fin (K' * L) → G) :
    prodFin f = prodFin fun k : Fin K' => prodFin fun j : Fin L => f (finProdFinEquiv (k, j)) := by
  have h := List.ofFn_mul f
  unfold prodFin
  rw [h, List.prod_flatten, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext k
  simp only [Function.comp]
  congr 2
  funext j
  congr 1
  ext
  simp [finProdFinEquiv, add_comm, mul_comm]

/-- Blocks: if for each `k` the set `S k` is covered by `β k` (all of length `L`), then products
`∏ₖ sₖ` with `sₖ ∈ S k` are covered by the concatenated family. -/
theorem CoverSet.blocks {K' L : ℕ} {S : Fin K' → Set G} {X : Set G} {β : Fin K' → Fin L → MulAut G}
    (h : ∀ k, CoverSet (S k) X (β k)) (s : Fin K' → G) (hs : ∀ k, s k ∈ S k) :
    ∃ x : Fin (K' * L) → G, (∀ i, x i ∈ X) ∧ prodFin s =
      prodFin fun i => twComm (β (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (x i) := by
  choose x hx e using fun k => h k (s k) (hs k)
  refine ⟨fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun i => hx _ _, ?_⟩
  rw [prodFin_blocks]
  simp only [Equiv.symm_apply_apply]
  congr 1
  funext k
  exact e k

end NikolovSegal.Quasisimple.LargeField.A
