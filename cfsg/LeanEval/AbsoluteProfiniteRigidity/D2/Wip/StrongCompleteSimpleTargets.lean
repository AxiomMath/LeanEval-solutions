module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteFiniteExtensions
public import Mathlib.GroupTheory.Subgroup.Simple

@[expose] public section

/-!
# Strong completeness reduced to finite simple targets

An abstract map to an arbitrary finite group can be treated along a
composition series.  This file carries out that elementary reduction without
choosing a composition series explicitly: take a maximal proper normal
subgroup of the range, use the simple quotient, and induct inside its open
preimage.

Consequently, the genuinely deep automatic-continuity input can be stated
only for abstract maps from topologically finitely generated profinite groups
to finite simple groups.  The cyclic simple targets still contain the
restricted-Burnside obstruction, while the nonabelian simple targets contain
the finite-simple-group part of Nikolov--Segal.
-/

open AbsoluteProfiniteRigidity

universe u

namespace Submission.StrongCompleteAttempt

noncomputable section

/-- Automatic continuity restricted to surjections onto finite simple
targets.  Quantifying over all topologically finitely generated profinite
sources makes the property available again after passing to an open
subgroup.  Surjections are enough because the composition-series reduction
only applies this input to quotient maps of the actual finite image. -/
def HasOpenFiniteSimpleKernels : Prop :=
  ∀ (P : ProfiniteGrp.{u}), TopologicallyFinitelyGenerated P →
    ∀ (F : Type u) [Group F] [Finite F] [IsSimpleGroup F]
      (f : P →* F), Function.Surjective f →
        IsOpen (f.ker : Set P)

private theorem quotient_isSimpleGroup_of_maximalProperNormal
    {F : Type u} [Group F] [Finite F] [Nontrivial F]
    (N : Subgroup F) [N.Normal]
    (hNmax : Maximal (fun K : Subgroup F ↦ K.Normal ∧ K ≠ ⊤) N) :
    IsSimpleGroup (F ⧸ N) := by
  let q : F →* F ⧸ N := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  rw [isSimpleGroup_iff]
  refine ⟨(QuotientGroup.nontrivial_iff).2 hNmax.prop.2, ?_⟩
  intro H hHnormal
  by_cases hHtop : H = ⊤
  · exact Or.inr hHtop
  · left
    let K : Subgroup F := Subgroup.comap q H
    have hKnormal : K.Normal := hHnormal.comap q
    have hKneTop : K ≠ ⊤ := by
      intro hKtop
      apply hHtop
      apply Subgroup.comap_injective hq
      simpa only [K, Subgroup.comap_top] using hKtop
    have hNleK : N ≤ K := by
      intro x hx
      change q x ∈ H
      have hqx : q x = 1 := by
        change QuotientGroup.mk' N x = 1
        exact (QuotientGroup.eq_one_iff x).2 hx
      rw [hqx]
      exact H.one_mem
    have hKleN : K ≤ N :=
      hNmax.le_of_ge ⟨hKnormal, hKneTop⟩ hNleK
    apply Subgroup.comap_injective hq
    change K = Subgroup.comap q (⊥ : Subgroup (F ⧸ N))
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact le_antisymm hKleN hNleK

/-- Openness of kernels for finite simple targets already implies the full
Nikolov--Segal strong-completeness statement.  Everything in this reduction
is finite extension theory; no power-width or restricted-Burnside input is
used here. -/
theorem stronglyComplete_of_openFiniteSimpleKernels
    (hsimple : HasOpenFiniteSimpleKernels.{u}) :
    ∀ (P : ProfiniteGrp.{u}),
      TopologicallyFinitelyGenerated P → StronglyComplete P := by
  intro P hP
  rw [stronglyComplete_iff_hasOpenFiniteKernels]
  intro F _ _ f
  have hsurjective :
      ∀ n : ℕ,
        ∀ (Q : ProfiniteGrp.{u}), TopologicallyFinitelyGenerated Q →
          ∀ (A : Type u) [Group A] [Finite A], Nat.card A = n →
            ∀ g : Q →* A, Function.Surjective g →
              IsOpen (g.ker : Set Q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro Q hQ A _ _ hcard g hg
        rcases subsingleton_or_nontrivial A with hA | hA
        · let _ : Subsingleton A := hA
          have hker : g.ker = ⊤ := by
            apply top_unique
            intro x hx
            change g x = 1
            exact Subsingleton.elim _ _
          rw [hker]
          exact isOpen_univ
        · let _ : Nontrivial A := hA
          let _ : Finite (Subgroup A) := inferInstance
          have hbot :
              (⊥ : Subgroup A).Normal ∧ (⊥ : Subgroup A) ≠ ⊤ :=
            ⟨by infer_instance, bot_ne_top⟩
          obtain ⟨N, _hbotN, hNmax⟩ :=
            Finite.exists_le_maximal
              (p := fun K : Subgroup A ↦ K.Normal ∧ K ≠ ⊤) hbot
          letI : N.Normal := hNmax.prop.1
          letI : IsSimpleGroup (A ⧸ N) :=
            quotient_isSimpleGroup_of_maximalProperNormal N hNmax
          let q : A →* A ⧸ N := QuotientGroup.mk' N
          let qg : Q →* A ⧸ N := q.comp g
          let K : Subgroup Q := Subgroup.comap g N
          have hqgker : qg.ker = K := by
            ext x
            exact QuotientGroup.eq_one_iff (g x)
          have hKopen : IsOpen (K : Set Q) := by
            rw [← hqgker]
            exact hsimple Q hQ (A ⧸ N) qg
              ((QuotientGroup.mk'_surjective N).comp hg)
          let V : OpenSubgroup Q := ⟨K, hKopen⟩
          let V' : ProfiniteGrp.{u} :=
            ProfiniteGrp.ofClosedSubgroup
              (⟨V.toSubgroup, V.isClosed⟩ : ClosedSubgroup Q)
          let gN : V →* N :=
            (g.domRestrict V.toSubgroup).codRestrict N (fun x ↦ x.2)
          have hgN : Function.Surjective gN := by
            intro y
            obtain ⟨x, hx⟩ := hg y.1
            have hxK : x ∈ K := by
              change g x ∈ N
              rw [hx]
              exact y.2
            refine ⟨⟨x, hxK⟩, ?_⟩
            apply Subtype.ext
            exact hx
          have hNcard : Nat.card N < Nat.card A := by
            apply lt_of_le_of_ne
            · exact N.card_le_card_group
            · intro heq
              exact hNmax.prop.2 ((N.card_eq_iff_eq_top).1 heq)
          have hNcard' : Nat.card N < n := by
            simpa only [hcard] using hNcard
          have hVfg : TopologicallyFinitelyGenerated V :=
            topologicallyFinitelyGenerated_openSubgroup Q hQ V
          have hgNopen : IsOpen (gN.ker : Set V) :=
            ih (Nat.card N) hNcard' V' hVfg N rfl gN hgN
          have hmapOpen : IsOpen
              (Subgroup.map V.toSubgroup.subtype gN.ker : Set Q) := by
            change IsOpen
              (V.toSubgroup.subtype '' (gN.ker : Set V))
            exact V.isOpen.isOpenMap_subtype_val _ hgNopen
          have hmapKer :
              Subgroup.map V.toSubgroup.subtype gN.ker = g.ker := by
            ext x
            constructor
            · rintro ⟨v, hv, rfl⟩
              change g v.1 = 1
              exact congrArg Subtype.val hv
            · intro hx
              change g x = 1 at hx
              have hxK : x ∈ K := by
                change g x ∈ N
                rw [hx]
                exact N.one_mem
              refine ⟨⟨x, hxK⟩, ?_, rfl⟩
              apply Subtype.ext
              exact hx
          rwa [hmapKer] at hmapOpen
  let R : Subgroup F := f.range
  let fR : P →* R := f.rangeRestrict
  have hfR : IsOpen (fR.ker : Set P) :=
    hsurjective (Nat.card R) P hP R rfl fR
      (MonoidHom.rangeRestrict_surjective f)
  rwa [MonoidHom.ker_rangeRestrict] at hfR

/-- The general strong-completeness theorem is equivalent to its restriction
to finite simple targets. -/
theorem stronglyComplete_all_topologicallyFinitelyGenerated_iff_simpleKernels :
    (∀ (P : ProfiniteGrp.{u}),
        TopologicallyFinitelyGenerated P → StronglyComplete P) ↔
      HasOpenFiniteSimpleKernels.{u} := by
  constructor
  · intro h P hP F _ _ _ f _hf
    exact h P hP f.ker (by infer_instance)
  · exact stronglyComplete_of_openFiniteSimpleKernels

end

end Submission.StrongCompleteAttempt
