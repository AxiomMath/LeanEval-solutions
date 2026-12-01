module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic

/-!
# Generic transfer of `AutCover` along central covers (node `lfU-cover`)

For a finite group `G` that is centrally closed (every finite central extension of `G` splits),
perfect, and a perfect `S` whose central quotient is a quotient of `G` by central elements, an
`AutCover` for `G` yields one for `S`. (Pattern of `QSTypeC.lean`, abstracted.)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open scoped commutatorElement

universe u w

/-- `G` is centrally closed with respect to finite extensions in universe `w`. -/
@[expose] def CentrallyClosed (G : Type) [Group G] : Prop :=
  ∀ {E : Type w} [Group E] [Finite E] (π : E →* G), Function.Surjective π →
    π.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, π (s g) = g

variable {G : Type} [Group G]

theorem su_lift_hom [Finite G] (hsec : CentrallyClosed.{0} G) {S : Type u} [Group S] (Φ : G →* S)
    (hΦ : Function.Surjective Φ) (hker : Φ.ker ≤ Subgroup.center G) (ψ : G →* S) :
    ∃ ψ' : G →* G, ∀ h, Φ (ψ' h) = ψ h := by
  let E : Subgroup (G × G) :=
    MonoidHom.eqLocus (Φ.comp (MonoidHom.fst _ _)) (ψ.comp (MonoidHom.snd _ _))
  let π : E →* G := (MonoidHom.snd _ _).comp E.subtype
  have hπ : Function.Surjective π := by
    intro h
    obtain ⟨g, hg⟩ := hΦ (ψ h)
    exact ⟨⟨(g, h), hg⟩, rfl⟩
  have hcen : π.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center G := by
      apply hker
      have : Φ x.1.1 = ψ x.1.2 := x.2
      rw [hx1, map_one] at this
      exact this
    apply Subtype.ext
    apply Prod.ext
    · exact Subgroup.mem_center_iff.1 hxc y.1.1
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := hsec π hπ hcen
  refine ⟨(MonoidHom.fst _ _).comp (E.subtype.comp σ), fun h => ?_⟩
  have h1 : Φ (σ h).1.1 = ψ (σ h).1.2 := (σ h).2
  have h2 : (σ h).1.2 = h := hσ h
  rw [h2] at h1
  exact h1

theorem su_lift_aut [Finite G] (hsec : CentrallyClosed.{0} G) (hperf : commutator G = ⊤)
    {S : Type u} [Group S] (Φ : G →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center G) (β : MulAut S) :
    ∃ β' : MulAut G, ∀ x, Φ (β' x) = β (Φ x) := by
  obtain ⟨b1, hb1⟩ := su_lift_hom hsec Φ hΦ hker ((β : S →* S).comp Φ)
  obtain ⟨b2, hb2⟩ := su_lift_hom hsec Φ hΦ hker (((β⁻¹ : MulAut S) : S →* S).comp Φ)
  have hdev : ∀ (c d : G →* G), (∀ x, Φ (c x) = Φ (d x)) → ∀ x, (d x)⁻¹ * c x ∈ Subgroup.center G := by
    intro c d h x
    apply hker
    show Φ ((d x)⁻¹ * c x) = 1
    rw [map_mul, map_inv, h x, inv_mul_cancel]
  have e1 : b1.comp b2 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have e2 : b2.comp b1 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have l1 : ∀ x, b2 (b1 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e2
  have l2 : ∀ x, b1 (b2 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e1
  exact ⟨{ toFun := b1, invFun := b2, left_inv := l1, right_inv := l2, map_mul' := map_mul b1 },
    fun x => hb1 x⟩

/-- A perfect finite `S` whose central quotient is `Q = G / (central)` is a quotient of `G`. -/
theorem su_exists_cover [Finite G] (hsec : CentrallyClosed.{u} G) {Q : Type} [Group Q]
    (q : G →* Q) (hqs : Function.Surjective q) (hqk : q.ker ≤ Subgroup.center G)
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S) (e : S ⧸ Subgroup.center S ≃* Q) :
    ∃ Φ : G →* S, Function.Surjective Φ ∧ ∀ g, e (QuotientGroup.mk (Φ g)) = q g := by
  let π : S →* Q := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center S))
  let E : Subgroup (S × G) :=
    MonoidHom.eqLocus (π.comp (MonoidHom.fst _ _)) (q.comp (MonoidHom.snd _ _))
  let p : E →* G := (MonoidHom.snd _ _).comp E.subtype
  have hπs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπk : ∀ s, π s = 1 ↔ s ∈ Subgroup.center S := fun s => by
    change e (QuotientGroup.mk s) = 1 ↔ _
    rw [map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff]
  have hEmem : ∀ x : E, π x.1.1 = q x.1.2 := fun x => x.2
  have hp : Function.Surjective p := by
    intro g
    obtain ⟨s, hs⟩ := hπs (q g)
    exact ⟨⟨(s, g), hs⟩, rfl⟩
  have hker : p.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center S := by
      rw [← hπk, hEmem x, hx1, map_one]
    apply Subtype.ext
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.1 hxc y.1.1)
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := hsec p hp hker
  let Φ : G →* S := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
  have hΦ' : ∀ g, π (Φ g) = q g := fun g => by
    have h := hEmem (σ g)
    have h2 : (σ g).1.2 = g := hσ g
    rw [h2] at h
    exact h
  have hcen : ∀ s, ∃ g, ∃ z ∈ Subgroup.center S, s = Φ g * z := by
    intro s
    obtain ⟨g, hg⟩ := hqs (π s)
    refine ⟨g, (Φ g)⁻¹ * s, ?_, by simp⟩
    rw [← hπk, map_mul, map_inv, hΦ', hg, inv_mul_cancel]
  refine ⟨Φ, ?_, hΦ'⟩
  have hcomm : commutator S ≤ Φ.range := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := hcen x
    obtain ⟨g', z', hz', rfl⟩ := hcen y
    have : ⁅Φ g * z, Φ g' * z'⁆ = ⁅Φ g, Φ g'⁆ :=
      DStar.TypeA.commutatorElement_mul_central hz hz'
    rw [this, ← map_commutatorElement]
    exact ⟨_, rfl⟩
  rw [hperf.commutator_eq_top, top_le_iff] at hcomm
  exact MonoidHom.range_eq_top.1 hcomm

/-- `AutCover` transfers along a surjection with a lifting property for automorphisms. -/
theorem su_autCover_of_cover {S : Type u} [Group S] {M : ℕ} (hG : AutCover G M)
    (Φ : G →* S) (hΦ : Function.Surjective Φ)
    (hlift : ∀ β : MulAut S, ∃ β' : MulAut G, ∀ x, Φ (β' x) = β (Φ x)) : AutCover S M := by
  intro β
  choose β' hβ' using fun i => hlift (β i)
  obtain ⟨ã, hã⟩ := hG β'
  refine ⟨fun i => Φ (ã i), fun g => ?_⟩
  have hcov : A.CoverSet (Set.univ : Set G) Set.univ
      (fun i => β' i * MulAut.conj (ã i)) := fun g _ => by
    obtain ⟨x, hx⟩ := hã g
    exact ⟨x, fun _ => trivial, hx⟩
  have hm := hcov.map Φ (β' := fun i => β i * MulAut.conj (Φ (ã i))) (fun i x => by
    simp [MulAut.mul_apply, MulAut.conj_apply, hβ'])
  obtain ⟨g0, hg0⟩ := hΦ g
  obtain ⟨x, -, hx⟩ := hm g ⟨g0, trivial, hg0⟩
  exact ⟨fun i => x i, hx⟩

end NikolovSegal.Quasisimple.LargeField.U
