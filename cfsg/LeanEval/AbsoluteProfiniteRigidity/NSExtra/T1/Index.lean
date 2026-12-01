module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Mono
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Transfer

/-!
# T1: passing to a normal subgroup of bounded index (NS12 Props. 4.4, 4.5; Lemmas 4.6–4.8)

The proof is organised in `Index/`: `Identities` (Lemmas 4.6, 4.7 as bijections), `Rep`/`Merge`
(reduction of a product of twisted commutators to a block), `Pigeon`/`Stages` (the pigeonhole
steps), `Blocks` (Prop. 4.5) and `Transfer` (averaging over fibres, end of Prop. 4.4).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Props. 4.4, 4.5, Lemmas 4.6–4.8.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- **NS12 Prop. 4.4.** If `Δ ⊴ Γ` with `|Γ : Δ| ≤ n`, then `P(Δ; D, ε)` implies
`P(Γ; n²D, ε)`. -/
theorem Robust.of_normal_index [Finite S] {Δ Γ : Subgroup (MulAut S)} (hΔΓ : Δ ≤ Γ)
    (hN : (Δ.subgroupOf Γ).Normal) {n : ℕ} (hn : (Δ.subgroupOf Γ).index ≤ n) {D : ℕ}
    {ε lam : ℝ} (h : Robust Δ D ε lam) : Robust Γ (n ^ 2 * D) ε lam := by
  intro α β hα hβ
  obtain ⟨B, hB, hBΔ, hrep⟩ := rep_blocks hΔΓ hN hn D
    (List.ofFn fun i : Fin (n ^ 2 * D) => (α i, β i))
    (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact ⟨hα i, hβ i⟩)
    (by simp [sq])
  subst hB
  have hBeq : B = List.ofFn fun i : Fin B.length => ((B.get i).1, (B.get i).2) := by
    simp
  refine RobustAt.of_rep (h (fun i => (B.get i).1) (fun i => (B.get i).2)
    (fun i => (hBΔ _ (List.get_mem B i)).1) (fun i => (hBΔ _ (List.get_mem B i)).2)) ?_
  rw [← hBeq]
  exact hrep

/-- Prop. 4.4 for `Γ = Aut(S)`. -/
theorem Robust.top_of_normal_index [Finite S] {Δ : Subgroup (MulAut S)} (hN : Δ.Normal)
    {n : ℕ} (hn : Δ.index ≤ n) {D : ℕ} {ε lam : ℝ} (h : Robust Δ D ε lam) :
    Robust (⊤ : Subgroup (MulAut S)) (n ^ 2 * D) ε lam :=
  Robust.of_normal_index le_top (hN.subgroupOf ⊤) (by rwa [← Subgroup.relIndex,
    Subgroup.relIndex_top_right]) h

end NikolovSegal.KeyThm.T1
