module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import Mathlib.GroupTheory.IsPerfect

/-!
# Node `lf-QS-transfer`: `AutCover` descends along a central cover

`Q` perfect and centrally closed (every central extension of `Q` splits), `Φ : Q →* S` surjective with
central kernel.  Then automorphisms of `S` lift to `Q` and `AutCover Q M → AutCover S M`.
Also: a perfect `S` with `S/Z(S) ≃* G` is a quotient of any such `Q → G`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open scoped commutatorElement

universe u

/-- `Q` is centrally closed. -/
@[expose] def CentrallyClosed.{w} (Q : Type) [Group Q] : Prop :=
  ∀ {E : Type w} [Group E] (π : E →* Q), Function.Surjective π → π.ker ≤ Subgroup.center E →
    ∃ σ : Q →* E, ∀ g, π (σ g) = g

theorem central_dev_eq {G H : Type*} [Group G] [Group H] (hG : commutator G = ⊤) (f g : G →* H)
    (hdev : ∀ x, (g x)⁻¹ * f x ∈ Subgroup.center H) : f = g := by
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

theorem lift_hom {Q : Type} [Group Q] (hc : CentrallyClosed.{0} Q) {S : Type u} [Group S]
    (Φ : Q →* S) (hΦ : Function.Surjective Φ) (hker : Φ.ker ≤ Subgroup.center Q) (ψ : Q →* S) :
    ∃ ψ' : Q →* Q, ∀ h, Φ (ψ' h) = ψ h := by
  let E : Subgroup (Q × Q) :=
    MonoidHom.eqLocus (Φ.comp (MonoidHom.fst _ _)) (ψ.comp (MonoidHom.snd _ _))
  let π : E →* Q := (MonoidHom.snd _ _).comp E.subtype
  have hπ : Function.Surjective π := by
    intro h
    obtain ⟨g, hg⟩ := hΦ (ψ h)
    exact ⟨⟨(g, h), hg⟩, rfl⟩
  have hcen : π.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center Q := by
      apply hker
      have : Φ x.1.1 = ψ x.1.2 := x.2
      rw [hx1, map_one] at this
      exact this
    apply Subtype.ext
    apply Prod.ext
    · exact Subgroup.mem_center_iff.1 hxc y.1.1
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := hc π hπ hcen
  refine ⟨(MonoidHom.fst _ _).comp (E.subtype.comp σ), fun h => ?_⟩
  have h1 : Φ (σ h).1.1 = ψ (σ h).1.2 := (σ h).2
  have h2 : (σ h).1.2 = h := hσ h
  rw [h2] at h1
  exact h1

theorem lift_aut {Q : Type} [Group Q] (hc : CentrallyClosed.{0} Q) (hperf : commutator Q = ⊤)
    {S : Type u} [Group S] (Φ : Q →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center Q) (β : MulAut S) :
    ∃ β' : MulAut Q, ∀ x, Φ (β' x) = β (Φ x) := by
  obtain ⟨b1, hb1⟩ := lift_hom hc Φ hΦ hker ((β : S →* S).comp Φ)
  obtain ⟨b2, hb2⟩ := lift_hom hc Φ hΦ hker (((β⁻¹ : MulAut S) : S →* S).comp Φ)
  have hdev : ∀ (c d : Q →* Q), (∀ x, Φ (c x) = Φ (d x)) → ∀ x, (d x)⁻¹ * c x ∈ Subgroup.center Q := by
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

/-- `AutCover` descends along a central cover. -/
theorem autCover_of_cover {Q : Type} [Group Q] (hc : CentrallyClosed.{0} Q) (hperf : commutator Q = ⊤)
    {S : Type u} [Group S] (Φ : Q →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center Q) {M : ℕ} (hQ : AutCover Q M) : AutCover S M := by
  intro β
  choose β' hβ' using fun i => lift_aut hc hperf Φ hΦ hker (β i)
  obtain ⟨ã, hã⟩ := hQ β'
  refine ⟨fun i => Φ (ã i), fun g => ?_⟩
  obtain ⟨q, rfl⟩ := hΦ g
  obtain ⟨x, hx⟩ := hã q
  refine ⟨fun i => Φ (x i), ?_⟩
  rw [hx, map_prodFin]
  congr 1
  funext i
  simp only [twComm, map_mul, map_inv, MulAut.mul_apply, MulAut.conj_apply, hβ']

/-- A perfect `S` with `S/Z(S) ≃* G` is a quotient of any centrally closed `Q ↠ G` with central
kernel. -/
theorem commutatorElement_mul_central {S : Type*} [Group S] {x y z z' : S}
    (hz : z ∈ Subgroup.center S) (hz' : z' ∈ Subgroup.center S) :
    ⁅x * z, y * z'⁆ = ⁅x, y⁆ := by
  have h1 : ∀ g, Commute z g := fun g => (Subgroup.mem_center_iff.1 hz g).symm
  have h2 : ∀ g, Commute z' g := fun g => (Subgroup.mem_center_iff.1 hz' g).symm
  have k1 : ∀ g a, z * (g * a) = g * (z * a) := fun g a => by
    rw [← mul_assoc, (h1 g).eq, mul_assoc]
  have k2 : ∀ g a, z' * (g * a) = g * (z' * a) := fun g a => by
    rw [← mul_assoc, (h2 g).eq, mul_assoc]
  simp only [commutatorElement_def, _root_.mul_inv_rev, mul_assoc]
  rw [k1 y, k1 z', mul_inv_cancel_left, k2 x⁻¹, mul_inv_cancel_left]

theorem exists_hom_of_quotient {Q : Type} [Group Q] (hc : CentrallyClosed.{u} Q) {G : Type*} [Group G]
    (π : Q →* G) (hπ : Function.Surjective π) (hπk : π.ker ≤ Subgroup.center Q)
    {S : Type u} [Group S] (hperf : Group.IsPerfect S) (e : (S ⧸ Subgroup.center S) ≃* G) :
    ∃ Φ : Q →* S, Function.Surjective Φ ∧ ∀ q, e (QuotientGroup.mk (Φ q)) = π q := by
  let p : S →* G := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center S))
  let E : Subgroup (S × Q) :=
    MonoidHom.eqLocus (p.comp (MonoidHom.fst _ _)) (π.comp (MonoidHom.snd _ _))
  let pr2 : E →* Q := (MonoidHom.snd _ _).comp E.subtype
  have hps : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hpk : ∀ s, p s = 1 ↔ s ∈ Subgroup.center S := fun s => by
    change e (QuotientGroup.mk s) = 1 ↔ _
    rw [map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff]
  have hEmem : ∀ x : E, p x.1.1 = π x.1.2 := fun x => x.2
  have hsurj : Function.Surjective pr2 := by
    intro q
    obtain ⟨s, hs⟩ := hps (π q)
    exact ⟨⟨(s, q), hs⟩, rfl⟩
  have hker : pr2.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center S := by
      rw [← hpk, hEmem x, hx1, map_one]
    apply Subtype.ext
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.1 hxc y.1.1)
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := hc pr2 hsurj hker
  let Φ : Q →* S := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
  have hΦ : ∀ q, p (Φ q) = π q := fun q => by
    have h := hEmem (σ q)
    have h2 : (σ q).1.2 = q := hσ q
    rw [h2] at h
    exact h
  have hcen : ∀ s, ∃ q, ∃ z ∈ Subgroup.center S, s = Φ q * z := by
    intro s
    obtain ⟨q, hq⟩ := hπ (p s)
    refine ⟨q, (Φ q)⁻¹ * s, ?_, by simp⟩
    rw [← hpk, map_mul, map_inv, hΦ, hq, inv_mul_cancel]
  refine ⟨Φ, ?_, fun q => hΦ q⟩
  have hcomm : commutator S ≤ Φ.range := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨g, z, hz, rfl⟩ := hcen x
    obtain ⟨g', z', hz', rfl⟩ := hcen y
    have : ⁅Φ g * z, Φ g' * z'⁆ = ⁅Φ g, Φ g'⁆ := commutatorElement_mul_central hz hz'
    rw [this, ← map_commutatorElement]
    exact ⟨_, rfl⟩
  rw [hperf.commutator_eq_top, top_le_iff] at hcomm
  exact MonoidHom.range_eq_top.1 hcomm

end NikolovSegal.Quasisimple.LargeField.QS
