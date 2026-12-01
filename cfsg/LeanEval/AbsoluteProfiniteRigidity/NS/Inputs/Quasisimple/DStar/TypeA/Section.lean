module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import CFSG.LieType.Steinberg.CentralExt.PSLMultiplier

/-!
# `δ*`, type A, node `qs-dstar-typeA-section`

A perfect group `S` with `S/Z(S) ≃* PSL_n(K)` is a quotient of `SL_n(K)`, in the range where the
corpus proves that `SL_n(K)` is centrally closed (`SLClosed.sl_exists_section_*`): pull back along
`SL_n(K) → PSL_n(K)` and split.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeA

open Matrix CFSG.LieType.Steinberg.CentralExt.SLClosed
open scoped MatrixGroups commutatorElement

universe u

/-- The range of `(n, K)` where the corpus proves `SL_n(K)` is centrally closed
(`n ≥ 3`, and `|K| ≥ 3` unless `n ≥ 5`, excluding `(3, 4)`). -/
@[expose] def GoodRange (n : ℕ) (K : Type) [Field K] : Prop :=
  5 ≤ n ∨ (3 ≤ n ∧ 3 ≤ Nat.card K ∧ ¬(n = 3 ∧ Nat.card K = 4))

/-- `SL_n(K)` is centrally closed on the good range. -/
theorem exists_section {n : ℕ} {K : Type} [Field K] [Finite K] (hr : GoodRange n K)
    {E : Type u} [Group E] {π : E →* SpecialLinearGroup (Fin n) K}
    (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E) :
    ∃ σ : SpecialLinearGroup (Fin n) K →* E, ∀ g, π (σ g) = g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by unfold GoodRange at hr; omega⟩
  unfold GoodRange at hr
  rcases hr with h5 | ⟨h3, hk, h34⟩
  · exact sl_exists_section_of_four_le (by omega) hπ hcen
  · by_cases h43 : m = 3 ∧ Nat.card K = 3
    · exact sl_exists_section_of_card_three (by omega) h43.2 hπ hcen
    · exact sl_exists_section_of_separating (by omega)
        (separating_of_card (by omega) (by omega) (by omega) h43) hπ hcen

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

/-- (`qs-dstar-typeA-section`) A perfect `S` with `S/Z(S) ≃* PSL_n(K)` is a quotient of
`SL_n(K)`: there is a surjection `Φ : SL_n(K) → S` compatible with the identification. -/
theorem exists_hom_of_psl {n : ℕ} {K : Type} [Field K] [Finite K] (hr : GoodRange n K)
    {S : Type u} [Group S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* PSL(n, K)) :
    ∃ Φ : SpecialLinearGroup (Fin n) K →* S, Function.Surjective Φ ∧
      ∀ g, e (QuotientGroup.mk (Φ g)) = QuotientGroup.mk g := by
  let π : S →* PSL(n, K) := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center S))
  let q : SpecialLinearGroup (Fin n) K →* PSL(n, K) :=
    QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) K))
  let E : Subgroup (S × SpecialLinearGroup (Fin n) K) :=
    MonoidHom.eqLocus (π.comp (MonoidHom.fst _ _)) (q.comp (MonoidHom.snd _ _))
  let p : E →* SpecialLinearGroup (Fin n) K := (MonoidHom.snd _ _).comp E.subtype
  have hπs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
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
  obtain ⟨σ, hσ⟩ := exists_section hr hp hker
  let Φ : SpecialLinearGroup (Fin n) K →* S := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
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
      commutatorElement_mul_central hz hz'
    rw [this, ← map_commutatorElement]
    exact ⟨_, rfl⟩
  rw [hperf.commutator_eq_top, top_le_iff] at hcomm
  exact MonoidHom.range_eq_top.1 hcomm

end NikolovSegal.Quasisimple.DStar.TypeA
