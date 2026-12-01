module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Section

/-!
# `δ*`, type U: abstract cover argument (node `qs-dstar-typeU-cover`)

Let `q : G → Q` be a surjection with central kernel, where `G` is finite and centrally closed
(every finite central extension of `G` splits).  If `S` is perfect with `S/Z(S) ≃* Q`, then `S` is a
quotient of `G`, and a commutator `⁅A,B⁆` of `G` that is central and generates `ker q` gives a
central commutator of `S` generating `Z(S)`.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open scoped commutatorElement

/-- `S` is perfect, `S/Z(S) ≃* Q`, `G ↠ Q` with central kernel, `G` centrally closed ⇒ `G ↠ S`. -/
theorem exists_hom_of_cover {G Q S : Type} [Group G] [Finite G] [Group Q] [Group S]
    (hperf : Group.IsPerfect S) (q : G →* Q) (hqs : Function.Surjective q)
    (hker : q.ker ≤ Subgroup.center G)
    (hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
      π.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, π (s g) = g)
    [Finite S] (e : (S ⧸ Subgroup.center S) ≃* Q) :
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
      TypeA.commutatorElement_mul_central hz hz'
    rw [this, ← map_commutatorElement]
    exact ⟨_, rfl⟩
  rw [hperf.commutator_eq_top, top_le_iff] at hcomm
  exact MonoidHom.range_eq_top.1 hcomm

/-- Central generator transfer. -/
theorem exists_gen_of_cover {G Q S : Type} [Group G] [Finite G] [Group Q] [Group S]
    (hperf : Group.IsPerfect S) (q : G →* Q) (hqs : Function.Surjective q)
    (hker : q.ker ≤ Subgroup.center G)
    (hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* G), Function.Surjective π →
      π.ker ≤ Subgroup.center E → ∃ s : G →* E, ∀ g, π (s g) = g)
    [Finite S] (e : (S ⧸ Subgroup.center S) ≃* Q) (A B : G)
    (hc : ⁅A, B⁆ ∈ Subgroup.center G) (hgen : q.ker ≤ Subgroup.zpowers ⁅A, B⁆) :
    ∃ a b : S, ⁅a, b⁆ ∈ Subgroup.center S ∧ Subgroup.center S ≤ Subgroup.zpowers ⁅a, b⁆ := by
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_hom_of_cover hperf q hqs hker hsec e
  refine ⟨Φ A, Φ B, ?_, ?_⟩
  · rw [← map_commutatorElement]
    exact Subgroup.mem_center_iff.2 fun g => by
      obtain ⟨g, rfl⟩ := hΦs g
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hc g).symm]
  · intro z hz
    obtain ⟨g, rfl⟩ := hΦs z
    have h1 : QuotientGroup.mk (Φ g) = (1 : S ⧸ Subgroup.center S) :=
      (QuotientGroup.eq_one_iff _).2 hz
    have h2 : q g = 1 := by rw [← hΦ, h1, map_one]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen h2)
    exact Subgroup.mem_zpowers_iff.2 ⟨k, by rw [← map_commutatorElement, ← map_zpow, hk]⟩

end NikolovSegal.Quasisimple.DStar.TypeU
