module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinBlock
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.SL2

/-!
# Generic assembly of the sign lemmas (node `om_lf_spinsign`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A
open scoped MatrixGroups

/-- Two `SL₂`-blocks stable under the (corrected) automorphisms cover the products of their
elements. -/
theorem sign_two_blocks {G K : Type} [Group G] [Field K] {M : ℕ} (hM : AutCover SL(2, K) M)
    (f : Fin 2 → (SL(2, K) →* G)) (hinj : ∀ k, Function.Injective (f k))
    (γ : Fin (2 * M) → MulAut G) (c : Fin (2 * M) → G)
    (hc : ∀ i k x, x ∈ (f k).range ↔ (γ i * MulAut.conj (c i)) x ∈ (f k).range)
    (Z : Set G) (hZ : ∀ z ∈ Z, ∃ s : Fin 2 → G, (∀ k, s k ∈ (f k).range) ∧ z = prodFin s) :
    ∃ a : Fin (2 * M) → G, ∀ z ∈ Z, ∃ y : Fin (2 * M) → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  have hA : ∀ k, AutCover (f k).range M := fun k =>
    AutCover.of_mulEquiv (MonoidHom.ofInjective (hinj k)) hM
  obtain ⟨a', ha'⟩ := blocks_cover (fun k => (f k).range) hA (fun i => γ i * MulAut.conj (c i))
    (fun k j x => hc (finProdFinEquiv (k, j)) k x) Z hZ
  refine ⟨fun i => c i * a' i, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := ha' z hz
  refine ⟨y, hy.trans ?_⟩
  congr 1
  funext i
  simp [map_mul, mul_assoc]

/-- Concatenating two slot families. -/
theorem sign_combine {G : Type} [Group G] {L₁ L₂ : ℕ} (Z₁ Z₂ : Set G)
    (h₁ : ∀ γ : Fin L₁ → MulAut G, ∃ a : Fin L₁ → G, ∀ z ∈ Z₁, ∃ y : Fin L₁ → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i))
    (h₂ : ∀ γ : Fin L₂ → MulAut G, ∃ a : Fin L₂ → G, ∀ z ∈ Z₂, ∃ y : Fin L₂ → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i))
    (γ : Fin (L₁ + L₂) → MulAut G) :
    ∃ a : Fin (L₁ + L₂) → G, ∀ z ∈ Z₁ ∪ Z₂, ∃ y : Fin (L₁ + L₂) → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨a₁, ha₁⟩ := h₁ (fun i => γ (Fin.castAdd L₂ i))
  obtain ⟨a₂, ha₂⟩ := h₂ (fun j => γ (Fin.natAdd L₁ j))
  have hβ : (fun i => γ i * MulAut.conj (Fin.append a₁ a₂ i)) =
      Fin.append (fun i => γ (Fin.castAdd L₂ i) * MulAut.conj (a₁ i))
        (fun j => γ (Fin.natAdd L₁ j) * MulAut.conj (a₂ j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  refine ⟨Fin.append a₁ a₂, fun z hz => ?_⟩
  have c₁ : CoverSet Z₁ (Set.univ : Set G) (fun i => γ (Fin.castAdd L₂ i) * MulAut.conj (a₁ i)) :=
    fun z hz => by
      obtain ⟨y, hy⟩ := ha₁ z hz
      exact ⟨y, fun _ => trivial, hy⟩
  have c₂ : CoverSet Z₂ (Set.univ : Set G) (fun j => γ (Fin.natAdd L₁ j) * MulAut.conj (a₂ j)) :=
    fun z hz => by
      obtain ⟨y, hy⟩ := ha₂ z hz
      exact ⟨y, fun _ => trivial, hy⟩
  rcases hz with hz | hz
  · obtain ⟨y, -, hy⟩ := (c₁.pad trivial (fun j => γ (Fin.natAdd L₁ j) * MulAut.conj (a₂ j))) z hz
    exact ⟨y, hy.trans (by congr 1; funext i; rw [← congrFun hβ i])⟩
  · obtain ⟨y, -, hy⟩ := (c₂.pad_left trivial (fun i => γ (Fin.castAdd L₂ i) *
      MulAut.conj (a₁ i))) z hz
    exact ⟨y, hy.trans (by congr 1; funext i; rw [← congrFun hβ i])⟩

end NikolovSegal.Quasisimple.LargeField.O
