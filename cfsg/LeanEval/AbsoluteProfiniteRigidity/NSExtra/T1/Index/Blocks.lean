module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Stages

/-!
# T1: `n² D` twisted commutators reduce to `D` blocks in `Δ` (NS12 Prop. 4.5)

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.5.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

namespace Rep

/-- Concatenation of lists: blocks concatenate. -/
theorem lprod_append {L₁ L₂ B₁ B₂ : List (MulAut S × MulAut S)} (h₁ : Rep B₁ (lprod L₁))
    (h₂ : Rep B₂ (lprod L₂)) : Rep (B₁ ++ B₂) (lprod (L₁ ++ L₂)) := by
  obtain ⟨e, he⟩ := ldom_append L₁ L₂
  convert (h₁.append h₂).comp_equiv e using 1
  funext x
  exact he x

/-- The empty block. -/
theorem lprod_nil : Rep ([] : List (MulAut S × MulAut S)) (lprod ([] : List (MulAut S × MulAut S))) :=
  ⟨PUnit, ⟨fun x => (PUnit.unit, x), fun r => r.2, fun _ => rfl, fun r => by
    obtain ⟨⟨⟩, r⟩ := r; rfl⟩, fun _ => 1, fun _ => 1, fun x => by simp [lprod]⟩

end Rep

/-- Splitting a long list into chunks of length `m`, each reducing to `d` blocks. -/
theorem rep_chunks {m d : ℕ} (Pin Pb : MulAut S × MulAut S → Prop)
    (H : ∀ L : List (MulAut S × MulAut S), (∀ p ∈ L, Pin p) → L.length = m →
      ∃ B : List (MulAut S × MulAut S), B.length = d ∧ (∀ p ∈ B, Pb p) ∧ Rep B (lprod L)) :
    ∀ (k : ℕ) (L : List (MulAut S × MulAut S)), (∀ p ∈ L, Pin p) → L.length = m * k →
      ∃ B : List (MulAut S × MulAut S), B.length = d * k ∧ (∀ p ∈ B, Pb p) ∧ Rep B (lprod L)
  | 0, L, _, hlen => by
    have : L = [] := List.length_eq_zero_iff.1 (by simpa using hlen)
    subst this
    exact ⟨[], by simp, by simp, Rep.lprod_nil⟩
  | k + 1, L, hL, hlen => by
    have h1 : (L.take m).length = m := by
      rw [List.length_take]; rw [Nat.mul_succ] at hlen; omega
    have h2 : (L.drop m).length = m * k := by
      rw [List.length_drop]; rw [Nat.mul_succ] at hlen; omega
    obtain ⟨B₁, hB₁, hP₁, r₁⟩ := H (L.take m) (fun p hp => hL p (List.mem_of_mem_take hp)) h1
    obtain ⟨B₂, hB₂, hP₂, r₂⟩ := rep_chunks Pin Pb H k (L.drop m)
      (fun p hp => hL p (List.mem_of_mem_drop hp)) h2
    refine ⟨B₁ ++ B₂, by simp [hB₁, hB₂, Nat.mul_succ]; ring, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hP₁ p hp
      · exact hP₂ p hp
    · have := r₁.lprod_append r₂
      rwa [List.take_append_drop] at this

variable {Γ Δ : Subgroup (MulAut S)}

/-- **NS12 Prop. 4.5**, in the language of blocks: `n² k` twisted commutators with automorphisms
in `Γ` reduce to `k` blocks with automorphisms in `Δ`. -/
theorem rep_blocks [Finite S] (hΔΓ : Δ ≤ Γ) (hN : (Δ.subgroupOf Γ).Normal) {n : ℕ}
    (hn : (Δ.subgroupOf Γ).index ≤ n) (k : ℕ) (L : List (MulAut S × MulAut S))
    (hL : ∀ p ∈ L, p.1 ∈ Γ ∧ p.2 ∈ Γ) (hlen : L.length = n * n * k) :
    ∃ B : List (MulAut S × MulAut S), B.length = k ∧ (∀ p ∈ B, p.1 ∈ Δ ∧ p.2 ∈ Δ) ∧
      Rep B (lprod L) := by
  have H1 : ∀ L : List (MulAut S × MulAut S), (∀ p ∈ L, p.1 ∈ Γ ∧ p.2 ∈ Γ) → L.length = n →
      ∃ B : List (MulAut S × MulAut S), B.length = 1 ∧ (∀ p ∈ B, p.1 ∈ Δ ∧ p.2 ∈ Γ) ∧
        Rep B (lprod L) := by
    intro L hL hl
    obtain ⟨γ, hγ, b, hb, h⟩ := rep_stage_one hN hn L hL hl.ge
    exact ⟨[(γ, b)], rfl, by simp [hγ, hb], h⟩
  have H2 : ∀ L : List (MulAut S × MulAut S), (∀ p ∈ L, p.1 ∈ Γ ∧ p.2 ∈ Γ) →
      L.length = n * n →
      ∃ B : List (MulAut S × MulAut S), B.length = 1 ∧ (∀ p ∈ B, p.1 ∈ Δ ∧ p.2 ∈ Δ) ∧
        Rep B (lprod L) := by
    intro L hL hl
    obtain ⟨B₁, hB₁, hP₁, r₁⟩ := rep_chunks _ _ H1 n L hL (by simpa using hl)
    obtain ⟨γ, hγ, δ, hδ, r₂⟩ := rep_stage_two hN hΔΓ hn B₁ hP₁ (by simp [hB₁])
    exact ⟨[(γ, δ)], rfl, by simp [hγ, hδ], r₁.trans r₂⟩
  obtain ⟨B, hB, hP, r⟩ := rep_chunks _ _ H2 k L hL hlen
  exact ⟨B, by simpa using hB, hP, r⟩

end NikolovSegal.KeyThm.T1
