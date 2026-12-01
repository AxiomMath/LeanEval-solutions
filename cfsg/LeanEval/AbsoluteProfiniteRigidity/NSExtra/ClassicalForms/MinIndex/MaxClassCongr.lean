module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClasses
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.Basic

/-!
# Invariance of `maxClassCount` and `minMaxIndex`; lower bounds from faithful actions

* `maxClassCount_congr`, `minMaxIndex_congr`: both invariants are preserved by group isomorphisms
  (an isomorphism maps coatoms to coatoms, preserves indices and conjugacy).
* `le_minMaxIndex_of_faithful`: for a finite simple group, a lower bound on the size of every
  faithful finite `G`-set is a lower bound on `minMaxIndex G` (`G` acts faithfully on `G ⧸ M`).
-/

@[expose] public section

open scoped Pointwise

namespace RandomGeneration

universe u v

/-- An isomorphism maps coatoms to coatoms. -/
theorem isCoatom_mapSubgroup_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : IsCoatom (e.mapSubgroup K) ↔ IsCoatom K :=
  OrderIso.isCoatom_iff _ _

/-- An isomorphism preserves the index of subgroups. -/
theorem index_mapSubgroup {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : (e.mapSubgroup K).index = K.index :=
  Subgroup.index_map_equiv K e

/-- An isomorphism intertwines the conjugation actions. -/
theorem mapSubgroup_conj_smul {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (g : ConjAct G) (K : Subgroup G) :
    e.mapSubgroup (g • K) = ConjAct.toConjAct (e (ConjAct.ofConjAct g)) • e.mapSubgroup K := by
  rw [conj_smul_eq_mapSubgroup, conj_smul_eq_mapSubgroup]
  ext y
  simp only [MulEquiv.mapSubgroup, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ConjAct.ofConjAct_toConjAct]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

theorem mapSubgroup_symm_mapSubgroup {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : e.symm.mapSubgroup (e.mapSubgroup K) = K := by
  ext x; simp [MulEquiv.mapSubgroup, Subgroup.mem_map]

theorem orbitRel_mapSubgroup {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    {a b : Subgroup G} (h : MulAction.orbitRel (ConjAct G) (Subgroup G) a b) :
    MulAction.orbitRel (ConjAct H) (Subgroup H) (e.mapSubgroup a) (e.mapSubgroup b) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct g)), (mapSubgroup_conj_smul e g b).symm⟩

theorem orbitRel_mapSubgroup_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    {a b : Subgroup G} :
    MulAction.orbitRel (ConjAct H) (Subgroup H) (e.mapSubgroup a) (e.mapSubgroup b) ↔
      MulAction.orbitRel (ConjAct G) (Subgroup G) a b := by
  refine ⟨fun h => ?_, orbitRel_mapSubgroup e⟩
  have := orbitRel_mapSubgroup e.symm h
  rwa [mapSubgroup_symm_mapSubgroup, mapSubgroup_symm_mapSubgroup] at this

/-- `minMaxIndex` is an isomorphism invariant. -/
theorem minMaxIndex_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    minMaxIndex G = minMaxIndex H := by
  unfold minMaxIndex
  congr 1
  ext n
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact ⟨e.mapSubgroup K, (isCoatom_mapSubgroup_iff e K).2 hK, index_mapSubgroup e K⟩
  · rintro ⟨K, hK, rfl⟩
    refine ⟨e.symm.mapSubgroup K, (isCoatom_mapSubgroup_iff e.symm K).2 hK, ?_⟩
    exact index_mapSubgroup e.symm K

/-- `maxClassCount` is an isomorphism invariant. -/
theorem maxClassCount_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    maxClassCount G = maxClassCount H := by
  unfold maxClassCount
  let φ : Quotient (MulAction.orbitRel (ConjAct G) (Subgroup G)) →
      Quotient (MulAction.orbitRel (ConjAct H) (Subgroup H)) :=
    Quotient.map' e.mapSubgroup (fun _ _ h => orbitRel_mapSubgroup e h)
  have hφ : Function.Injective φ := by
    intro x y
    induction x using Quotient.inductionOn' with | _ a => ?_
    induction y using Quotient.inductionOn' with | _ b => ?_
    intro h
    exact Quotient.sound' ((orbitRel_mapSubgroup_iff e).1 (Quotient.exact' h))
  have himg : (fun M : Subgroup H => Quotient.mk (MulAction.orbitRel (ConjAct H) (Subgroup H)) M)
      '' {M | IsCoatom M} = φ '' ((fun M : Subgroup G =>
        Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) M) '' {M | IsCoatom M}) := by
    ext z
    constructor
    · rintro ⟨K, hK, rfl⟩
      refine ⟨_, ⟨e.symm.mapSubgroup K, (isCoatom_mapSubgroup_iff e.symm K).2 hK, rfl⟩, ?_⟩
      show Quotient.mk _ (e.mapSubgroup (e.symm.mapSubgroup K)) = _
      congr 1
      ext x; simp [MulEquiv.mapSubgroup, Subgroup.mem_map]
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨e.mapSubgroup K, (isCoatom_mapSubgroup_iff e K).2 hK, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ hφ]

/-- A lower bound on all faithful finite `G`-sets bounds `minMaxIndex G` for simple `G`. -/
theorem le_minMaxIndex_of_faithful (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (n : ℕ)
    (h : ∀ (Ω : Type u) [MulAction G Ω] [Finite Ω] [FaithfulSMul G Ω], n ≤ Nat.card Ω) :
    n ≤ minMaxIndex G := by
  obtain ⟨M, hM, hidx⟩ := exists_isCoatom_index_eq_minMaxIndex G
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ M)) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases (MonoidHom.normal_ker (MulAction.toPermHom G (G ⧸ M))).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hM.1
      rw [eq_top_iff]
      intro g _
      have : g ∈ (MulAction.toPermHom G (G ⧸ M)).ker := by rw [h]; trivial
      have h2 : g • ((1 : G) : G ⧸ M) = ((1 : G) : G ⧸ M) := by
        simpa using congrArg (fun f => f ((1 : G) : G ⧸ M)) ((MonoidHom.mem_ker).1 this)
      change ((g * 1 : G) : G ⧸ M) = ((1:G) : G ⧸ M) at h2
      rw [mul_one, QuotientGroup.eq] at h2
      simpa using h2
  haveI : FaithfulSMul G (G ⧸ M) := ⟨fun {a b} hab => hinj (Equiv.ext hab)⟩
  rw [← hidx]
  exact h (G ⧸ M)

end RandomGeneration
