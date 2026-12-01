module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Merge
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Pigeon
public import Mathlib.GroupTheory.Index

/-!
# T1: the two pigeonhole stages (NS12 Prop. 4.5)

Let `Δ ⊴ Γ ≤ Aut S` with `|Γ : Δ| ≤ n`.
* `rep_stage_one`: `n` twisted commutators with automorphisms in `Γ` reduce to one block `[(γ, b)]`
  with `γ ∈ Δ`, `b ∈ Γ`;
* `rep_stage_two`: `n` twisted commutators `T_{γᵢ,βᵢ}` with `γᵢ ∈ Δ`, `βᵢ ∈ Γ` reduce to one
  block `[(γ, δ)]` with `γ, δ ∈ Δ`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.5.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- The automorphism group of a finite group is finite. -/
instance [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun e : MulAut S => (e : S → S)) DFunLike.coe_injective

namespace Rep

variable {B R : List (MulAut S × MulAut S)}

/-- Surrounding a reducing block by arbitrary other factors. -/
theorem sandwich (A C : List (MulAut S × MulAut S)) (h : Rep B (lprod R)) :
    Rep B (lprod (A ++ R ++ C)) := by
  have h1 := (h.mul_left (lprod A)).mul_right (lprod C)
  obtain ⟨e₁, he₁⟩ := ldom_append (A ++ R) C
  obtain ⟨e₂, he₂⟩ := ldom_append A R
  let e : LDom (A ++ R ++ C) ≃ (LDom A × LDom R) × LDom C :=
    e₁.trans (Equiv.prodCongr e₂ (Equiv.refl _))
  convert h1.comp_equiv e using 1
  funext x
  simp [e, he₁, he₂]

end Rep

variable {Γ Δ : Subgroup (MulAut S)}

/-- Lifting a list of pairs of elements of `Γ`. -/
theorem exists_lift (Γ : Subgroup (MulAut S)) :
    ∀ L : List (MulAut S × MulAut S), (∀ p ∈ L, p.1 ∈ Γ ∧ p.2 ∈ Γ) →
      ∃ L' : List (Γ × Γ), L'.map (fun p => ((p.1 : MulAut S), (p.2 : MulAut S))) = L
  | [], _ => ⟨[], rfl⟩
  | p :: L, h => by
    obtain ⟨L', hL'⟩ := exists_lift Γ L (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨(⟨p.1, (h p (by simp)).1⟩, ⟨p.2, (h p (by simp)).2⟩) :: L', by simp [hL']⟩

section Normal

variable (hN : (Δ.subgroupOf Γ).Normal)

include hN in
/-- A trivial product in `Γ ⧸ Δ` gives a product lying in `Δ`. -/
theorem mem_of_run (proj : Γ × Γ → Γ) (g : List (Γ × Γ))
    (h : (g.map fun p => QuotientGroup.mk' (Δ.subgroupOf Γ) (proj p)).reverse.prod = 1) :
    (g.map fun p => ((proj p : Γ) : MulAut S)).reverse.prod ∈ Δ := by
  have h1 : QuotientGroup.mk' (Δ.subgroupOf Γ) ((g.map proj).reverse.prod) = 1 := by
    rw [map_list_prod, List.map_reverse, List.map_map]
    exact h
  have h2 := (QuotientGroup.eq_one_iff _).1 h1
  rw [Subgroup.mem_subgroupOf] at h2
  have h3 : (((g.map proj).reverse.prod : Γ) : MulAut S) =
      (((g.map proj).reverse).map Γ.subtype).prod := map_list_prod Γ.subtype _
  convert h2 using 1
  simp [h3, List.map_reverse, List.map_map, Function.comp_def]

variable [Finite S]

include hN in
/-- **Stage 1.** -/
theorem rep_stage_one {n : ℕ} (hn : (Δ.subgroupOf Γ).index ≤ n)
    (L : List (MulAut S × MulAut S)) (hL : ∀ p ∈ L, p.1 ∈ Γ ∧ p.2 ∈ Γ) (hlen : n ≤ L.length) :
    ∃ γ ∈ Δ, ∃ b ∈ Γ, Rep [(γ, b)] (lprod L) := by
  obtain ⟨L', rfl⟩ := exists_lift Γ L hL
  haveI : Finite (Γ ⧸ Δ.subgroupOf Γ) := inferInstance
  have hG : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n := by
    rw [← Subgroup.index_eq_card]; exact hn
  obtain ⟨l₁, c, m, l₂, hl, hrun⟩ := exists_run hG
    (fun p : Γ × Γ => QuotientGroup.mk' (Δ.subgroupOf Γ) p.1) L' (by simpa using hlen)
  have hΔ := mem_of_run hN Prod.fst (c :: m) hrun
  subst hl
  obtain ⟨b, hb, h⟩ := rep_run_first ((c.1 : MulAut S), (c.2 : MulAut S))
    (m.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
  have hb' : b ∈ Γ := by
    simp only [List.map_cons, List.map_map] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact c.2.2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact p.2.2
  have h' := h.sandwich (l₁.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
      (l₂.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
  refine ⟨((c :: m).map fun p => ((p.1 : Γ) : MulAut S)).reverse.prod, hΔ, b, hb', ?_⟩
  have key : (l₁ ++ c :: m ++ l₂).map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) =
      l₁.map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) ++
        (((c.1 : MulAut S), (c.2 : MulAut S)) :: m.map (fun p : Γ × Γ =>
          ((p.1 : MulAut S), (p.2 : MulAut S)))) ++
        l₂.map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) := by
    simp [List.map_append]
  have hγ : ((c :: m).map fun p => ((p.1 : Γ) : MulAut S)).reverse.prod =
      ((m.map fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))).map Prod.fst).reverse.prod *
        (c.1 : MulAut S) := by
    simp [List.map_map, Function.comp_def]
  rw [hγ, key]
  exact h'

include hN in
/-- **Stage 2.** -/
theorem rep_stage_two (hΔΓ : Δ ≤ Γ) {n : ℕ} (hn : (Δ.subgroupOf Γ).index ≤ n)
    (L : List (MulAut S × MulAut S)) (hL : ∀ p ∈ L, p.1 ∈ Δ ∧ p.2 ∈ Γ) (hlen : n ≤ L.length) :
    ∃ γ ∈ Δ, ∃ δ ∈ Δ, Rep [(γ, δ)] (lprod L) := by
  obtain ⟨L', rfl⟩ := exists_lift Γ L (fun p hp => ⟨hΔΓ (hL p hp).1, (hL p hp).2⟩)
  have hG : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n := by
    rw [← Subgroup.index_eq_card]; exact hn
  obtain ⟨l₁, c, m, l₂, hl, hrun⟩ := exists_run hG
    (fun p : Γ × Γ => QuotientGroup.mk' (Δ.subgroupOf Γ) p.2) L' (by simpa using hlen)
  have hΔ := mem_of_run hN Prod.snd (c :: m) hrun
  subst hl
  have h := rep_run_second ((c.1 : MulAut S), (c.2 : MulAut S))
    (m.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
  have h' := h.sandwich (l₁.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
      (l₂.map fun p => ((p.1 : MulAut S), (p.2 : MulAut S)))
  have hc : (c.1 : MulAut S) ∈ Δ :=
    (hL _ (List.mem_map.2 ⟨c, by simp, rfl⟩)).1
  refine ⟨c.1, hc, ((c :: m).map fun p => ((p.2 : Γ) : MulAut S)).reverse.prod, hΔ, ?_⟩
  have key : (l₁ ++ c :: m ++ l₂).map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) =
      l₁.map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) ++
        (((c.1 : MulAut S), (c.2 : MulAut S)) :: m.map (fun p : Γ × Γ =>
          ((p.1 : MulAut S), (p.2 : MulAut S)))) ++
        l₂.map (fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))) := by
    simp [List.map_append]
  have hγ : ((c :: m).map fun p => ((p.2 : Γ) : MulAut S)).reverse.prod =
      ((m.map fun p : Γ × Γ => ((p.1 : MulAut S), (p.2 : MulAut S))).map Prod.snd).reverse.prod *
        (c.2 : MulAut S) := by
    simp [List.map_map, Function.comp_def]
  rw [hγ, key]
  exact h'

end Normal

end NikolovSegal.KeyThm.T1
