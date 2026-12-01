module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Abel

set_option maxSynthPendingDepth 3

/-!
# Abstract Kummer lemma (node `T2`)

`B/2B` is finite for the fixed points `B = D^Γ` of a group `Γ` acting on an abelian group `D`,
provided `D[2]` is finite, `B ⊆ 2D`, and a finite-index subgroup `N ≤ Γ` fixes every "half"
`Q` (`2Q ∈ B`).  This is the injection `B/2B ↪ Hom(Γ/N, D[2])`, `P ↦ (g ↦ gQ − Q)`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak

/-- **Abstract Kummer lemma.** -/
theorem finite_quotient_fixed_of_kummer {Γ D : Type*} [Group Γ] [AddCommGroup D]
    [DistribMulAction Γ D] (N : Subgroup Γ) [N.FiniteIndex]
    (hT : Finite {x : D // 2 • x = 0})
    (hdiv : ∀ P ∈ FixedPoints.addSubgroup Γ D, ∃ Q : D, 2 • Q = P)
    (hN : ∀ Q : D, 2 • Q ∈ FixedPoints.addSubgroup Γ D → ∀ n ∈ N, n • Q = Q) :
    Finite (↥(FixedPoints.addSubgroup Γ D) ⧸
      (nsmulAddMonoidHom (α := ↥(FixedPoints.addSubgroup Γ D)) 2).range) := by
  classical
  set B := FixedPoints.addSubgroup Γ D with hB
  have hmemB : ∀ x : D, x ∈ B ↔ ∀ g : Γ, g • x = x := fun x => Iff.rfl
  choose Q hQ using fun P : B => hdiv P.1 P.2
  have hQB : ∀ P : B, 2 • Q P ∈ B := fun P => by rw [hQ P]; exact P.2
  -- the Kummer cocycle on coset representatives
  have hT2 : ∀ (P : B) (g : Γ), 2 • (g • Q P - Q P) = 0 := by
    intro P g
    have h2 : 2 • (g • Q P) = 2 • Q P := by
      rw [← smul_comm g (2 : ℕ) (Q P)]; exact hQB P g
    rw [smul_sub, h2, sub_self]
  let F : B → (Γ ⧸ N → {x : D // 2 • x = 0}) := fun P x => ⟨x.out • Q P - Q P, hT2 P _⟩
  -- `g • Q` only depends on the coset of `g`
  have hcoset : ∀ (P : B) (g : Γ), g • Q P - Q P = (g : Γ ⧸ N).out • Q P - Q P := by
    intro P g
    obtain ⟨h, hg⟩ := QuotientGroup.mk_out_eq_mul N g
    rw [hg, mul_smul, hN _ (hQB P) h h.2]
  have hkey : ∀ P P' : B, F P = F P' →
      (QuotientAddGroup.mk P : ↥B ⧸ (nsmulAddMonoidHom (α := ↥B) 2).range) = QuotientAddGroup.mk P' := by
    intro P P' hFF
    have hfix : ∀ g : Γ, g • (Q P - Q P') = Q P - Q P' := by
      intro g
      have := congrArg Subtype.val (congrFun hFF (g : Γ ⧸ N))
      simp only [F] at this
      have e1 := hcoset P g
      have e2 := hcoset P' g
      have h3 : g • Q P - Q P = g • Q P' - Q P' := by rw [e1, e2, this]
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 h3
    have hmem : Q P - Q P' ∈ B := fun g => hfix g
    refine (QuotientAddGroup.eq).2 ?_
    have hmem' : Q P' - Q P ∈ B := by
      have := B.neg_mem hmem; rwa [neg_sub] at this
    refine ⟨⟨Q P' - Q P, hmem'⟩, ?_⟩
    apply Subtype.ext
    change 2 • (Q P' - Q P) = -(P : D) + (P' : D)
    rw [smul_sub, hQ P, hQ P']; abel
  haveI : Finite (Γ ⧸ N) := N.finite_quotient_of_finiteIndex
  haveI : Finite (Set.range F) := inferInstance
  refine Finite.of_surjective
    (fun y : Set.range F => (QuotientAddGroup.mk (Classical.choose y.2) : ↥B ⧸ _)) ?_
  intro z
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨⟨F P, P, rfl⟩, ?_⟩
  exact hkey _ _ (Classical.choose_spec (⟨P, rfl⟩ : F P ∈ Set.range F))

end KLOS.MordellWeil.Weak

end
