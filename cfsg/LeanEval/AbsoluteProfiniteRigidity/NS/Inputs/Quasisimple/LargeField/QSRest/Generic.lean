module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Section

/-!
# Generic lemmas for the non-`A_r` Lie-type large-field cover (`qs-qsrest`)

* `qsr_autCover_of_centerFree`: if `Z(S) = 1`, transfer along `S ≃* S/Z(S) ≃* Q`.
* `qsr_autCover_of_centralCover`: a finite perfect group `G` with a central cover `G ↠ Q` which is
  centrally closed (every finite central extension of `G` splits) transfers `AutCover G M` to every
  finite perfect `S` with `S/Z(S) ≃* Q`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open NikolovSegal.Quasisimple
open scoped commutatorElement

universe u w

/-- Every finite central extension (in universe `v`) of `G` splits. -/
@[expose] def CenClosed.{v} (G : Type) [Group G] : Prop :=
  ∀ (E : Type v) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
    π.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, π (s g) = g

theorem CenClosed.of_mulEquiv {G H : Type} [Group G] [Group H] (f : G ≃* H)
    (h : CenClosed.{w} G) : CenClosed.{w} H := by
  intro E _ _ π hπ hker
  have hs : Function.Surjective (f.symm.toMonoidHom.comp π) := f.symm.surjective.comp hπ
  have hk : (f.symm.toMonoidHom.comp π).ker ≤ Subgroup.center E := by
    intro x hx
    apply hker
    have : f.symm (π x) = 1 := hx
    simpa using this
  obtain ⟨s, hsec⟩ := h E (f.symm.toMonoidHom.comp π) hs hk
  refine ⟨s.comp f.symm.toMonoidHom, fun g => ?_⟩
  have := hsec (f.symm g)
  have h2 : f.symm (π (s (f.symm g))) = f.symm g := this
  simpa using congrArg f h2

/-- Central closedness for finite extensions in `Type` implies it in every universe. -/
theorem CenClosed.lift {G : Type} [Group G] (h : CenClosed.{0} G) : CenClosed.{w} G := by
  intro E _ _ π hπ hk
  haveI : Small.{0} E := inferInstance
  let m : Shrink.{0} E ≃* E := Shrink.mulEquiv
  have hπ' : Function.Surjective (π.comp m.toMonoidHom) := hπ.comp m.surjective
  have hk' : (π.comp m.toMonoidHom).ker ≤ Subgroup.center (Shrink.{0} E) := by
    intro x hx
    have hx' : π (m x) = 1 := hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply m.injective
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.1 (hk hx') (m y)
  haveI : Finite (Shrink.{0} E) := Finite.of_equiv E (equivShrink E)
  obtain ⟨s, hs⟩ := h (Shrink.{0} E) (π.comp m.toMonoidHom) hπ' hk'
  refine ⟨m.toMonoidHom.comp s, fun g => ?_⟩
  exact hs g

/-- (a) If `Z(S) = 1` then `S ≃* Q`, and `AutCover` transfers. -/
theorem qsr_autCover_of_centerFree {Q : Type*} [Group Q] {S : Type u} [Group S]
    (hZ : Subgroup.center S = ⊥) (e : S ⧸ Subgroup.center S ≃* Q) {M : ℕ} (h : AutCover Q M) :
    AutCover S M :=
  AutCover.of_mulEquiv
    ((QuotientGroup.quotientBot.symm.trans ((QuotientGroup.quotientMulEquivOfEq hZ.symm).trans e)).symm)
    h

/-- Lift the surjection `G ↠ Q` to a surjection `Φ : G ↠ S` onto any finite perfect `S` with
`S/Z(S) ≃* Q`, when `G` is centrally closed. -/
theorem qsr_exists_cover_hom {G Q : Type} [Group G] [Finite G] [Group Q] {S : Type u} [Group S]
    [Finite S] (hperf : Group.IsPerfect S) (q : G →* Q) (hqs : Function.Surjective q)
    (hsec : CenClosed.{u} G) (e : (S ⧸ Subgroup.center S) ≃* Q) :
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
  have hkerp : p.ker ≤ Subgroup.center E := by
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
  obtain ⟨σ, hσ⟩ := hsec E p hp hkerp
  let Φ : G →* S := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
  have hΦ : ∀ g, π (Φ g) = q g := fun g => by
    have h := hEmem (σ g)
    have h2 : (σ g).1.2 = g := hσ g
    rw [h2] at h
    exact h
  have hcen : ∀ s, ∃ g, ∃ z ∈ Subgroup.center S, s = Φ g * z := by
    intro s
    obtain ⟨g, hg⟩ := hqs (π s)
    refine ⟨g, (Φ g)⁻¹ * s, ?_, by simp⟩
    rw [← hπk, map_mul, map_inv, hΦ, hg, inv_mul_cancel]
  refine ⟨Φ, ?_, hΦ⟩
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

/-- Homomorphisms from a perfect group whose pointwise deviation is central are equal. -/
theorem qsr_central_dev_eq {G H : Type*} [Group G] [Group H] (hG : commutator G = ⊤)
    (f g : G →* H) (hdev : ∀ x, (g x)⁻¹ * f x ∈ Subgroup.center H) : f = g := by
  let φ : G →* Subgroup.center H :=
    MonoidHom.mk' (fun x => ⟨(g x)⁻¹ * f x, hdev x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hdev x) (g y)⁻¹
      show (g (x * y))⁻¹ * f (x * y) = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y)
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      calc (g y)⁻¹ * (g x)⁻¹ * (f x * f y) = (g y)⁻¹ * ((g x)⁻¹ * f x) * f y := by group
        _ = ((g y)⁻¹ * ((g x)⁻¹ * f x)) * f y := rfl
        _ = (((g x)⁻¹ * f x) * (g y)⁻¹) * f y := by rw [hc]
        _ = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y) := by group)
  ext x
  have hk : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by rw [hG]; trivial)
  have h1 := congrArg Subtype.val (show φ x = 1 from hk)
  have h2 : (g x)⁻¹ * f x = 1 := h1
  exact (inv_mul_eq_one.mp h2).symm

/-- Lifting homomorphisms `G → S` along a surjection `Φ : G ↠ S` with central kernel when `G` is
centrally closed. -/
theorem qsr_lift_hom {G : Type} [Group G] [Finite G] (hsec : CenClosed.{0} G) {S : Type u}
    [Group S] (Φ : G →* S) (hΦ : Function.Surjective Φ) (hker : Φ.ker ≤ Subgroup.center G)
    (ψ : G →* S) : ∃ ψ' : G →* G, ∀ h, Φ (ψ' h) = ψ h := by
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
  obtain ⟨σ, hσ⟩ := hsec E π hπ hcen
  refine ⟨(MonoidHom.fst _ _).comp (E.subtype.comp σ), fun h => ?_⟩
  have h1 : Φ (σ h).1.1 = ψ (σ h).1.2 := (σ h).2
  have h2 : (σ h).1.2 = h := hσ h
  rw [h2] at h1
  exact h1

/-- Automorphisms of `S` lift to automorphisms of the perfect centrally closed cover `G`. -/
theorem qsr_lift_aut {G : Type} [Group G] [Finite G] (hperf : Group.IsPerfect G)
    (hsec : CenClosed.{0} G) {S : Type u} [Group S] (Φ : G →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center G) (β : MulAut S) :
    ∃ β' : MulAut G, ∀ x, Φ (β' x) = β (Φ x) := by
  have hc : commutator G = ⊤ := hperf.commutator_eq_top
  obtain ⟨b1, hb1⟩ := qsr_lift_hom hsec Φ hΦ hker ((β : S →* S).comp Φ)
  obtain ⟨b2, hb2⟩ := qsr_lift_hom hsec Φ hΦ hker (((β⁻¹ : MulAut S) : S →* S).comp Φ)
  have hdev : ∀ (c d : G →* G), (∀ x, Φ (c x) = Φ (d x)) → ∀ x, (d x)⁻¹ * c x ∈ Subgroup.center G := by
    intro c d h x
    apply hker
    show Φ ((d x)⁻¹ * c x) = 1
    rw [map_mul, map_inv, h x, inv_mul_cancel]
  have e1 : b1.comp b2 = MonoidHom.id _ := by
    apply qsr_central_dev_eq hc
    apply hdev
    intro x
    simp [hb1, hb2]
  have e2 : b2.comp b1 = MonoidHom.id _ := by
    apply qsr_central_dev_eq hc
    apply hdev
    intro x
    simp [hb1, hb2]
  have l1 : ∀ x, b2 (b1 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e2
  have l2 : ∀ x, b1 (b2 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e1
  exact ⟨{ toFun := b1, invFun := b2, left_inv := l1, right_inv := l2, map_mul' := map_mul b1 },
    fun x => hb1 x⟩

/-- (b) `AutCover` descends from a centrally closed perfect cover `G ↠ Q` to every finite perfect
`S` with `S/Z(S) ≃* Q`. -/
theorem qsr_autCover_of_centralCover {G Q : Type} [Group G] [Finite G] [Group Q]
    (hperf : Group.IsPerfect G) (q : G →* Q) (hqs : Function.Surjective q)
    (hqk : q.ker ≤ Subgroup.center G) (hsec0 : CenClosed.{0} G) (hsecu : CenClosed.{u} G) {M : ℕ}
    (hG : AutCover G M) {S : Type u} [Group S] [Finite S] (hS : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* Q) : AutCover S M := by
  obtain ⟨Φ, hΦ, hΦe⟩ := qsr_exists_cover_hom hS q hqs hsecu e
  have hker : Φ.ker ≤ Subgroup.center G := by
    intro g hg
    apply hqk
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact this.symm
  intro β
  choose β' hβ' using fun i => qsr_lift_aut hperf hsec0 Φ hΦ hker (β i)
  obtain ⟨ã, hã⟩ := hG β'
  refine ⟨fun i => Φ (ã i), fun g => ?_⟩
  obtain ⟨g0, hg0⟩ := hΦ g
  obtain ⟨x, hx⟩ := hã g0
  refine ⟨fun i => Φ (x i), ?_⟩
  rw [← hg0, hx, map_prodFin]
  congr 1
  funext i
  simp [MulAut.mul_apply, MulAut.conj_apply, hβ']

/-- A non-abelian simple group is perfect. -/
theorem qsr_isPerfect_of_simple {G : Type*} [Group G] [IsSimpleGroup G] (h : ¬ IsMulCommutative G) :
    Group.IsPerfect G := by
  refine ⟨?_⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h0 | h0
  · exfalso
    apply h
    refine ⟨⟨fun a b => ?_⟩⟩
    have : ⁅a, b⁆ ∈ commutator G := Subgroup.commutator_mem_commutator trivial trivial
    rw [h0, Subgroup.mem_bot] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 this)
  · exact h0

/-- `AutCover` descends from a non-abelian finite simple centrally closed `Q` to every finite
perfect `S` with `S/Z(S) ≃* Q`. -/
theorem qsr_autCover_of_simple_closed {Q : Type} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hnc : ¬ IsMulCommutative Q) (h0 : CenClosed.{0} Q) (hu : CenClosed.{u} Q) {M : ℕ}
    (hQ : AutCover Q M) {S : Type u} [Group S] [Finite S] (hS : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* Q) : AutCover S M :=
  qsr_autCover_of_centralCover (qsr_isPerfect_of_simple hnc) (MonoidHom.id Q)
    Function.surjective_id (by simp) h0 hu hQ hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
