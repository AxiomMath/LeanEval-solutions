module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# T1-Outer: `Aut(S) ↪ Aut(S/Z(S))` for perfect `S`

An automorphism of `S` induces one of `S/Z(S)`; for perfect `S` this is injective, maps `Inn S`
into `Inn (S/Z)`, and hence `|Aut S : Inn S| ≤ |Aut(S/Z) : Inn(S/Z)|`.

Blueprint node: `AutQuot` ("e ≤ |Out(S/Z)|"), the reduction step of the "Outer route for Lie type" in `BLUEPRINT.md`.
Main result: `|Aut S : Inn S| ≤ |Aut(S/Z) : Inn(S/Z)|` for perfect `S`.
Reference: standard group theory; used in the outer-route argument of Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

/-- An automorphism of `S` induces one of `S/Z(S)`. -/
noncomputable def MulAut.toCenterQuot (S : Type*) [Group S] :
    MulAut S →* MulAut (S ⧸ Subgroup.center S) where
  toFun α := QuotientGroup.congr (Subgroup.center S) (Subgroup.center S) α
    ((Subgroup.characteristic_iff_map_eq.1 inferInstance) α)
  map_one' := by ext x; induction x using QuotientGroup.induction_on; rfl
  map_mul' α β := by ext x; induction x using QuotientGroup.induction_on; rfl

/-- The induced automorphism of `S/Z(S)` acts on the class of `x` as the class of `α x`. -/
theorem MulAut.toCenterQuot_mk {S : Type*} [Group S] (α : MulAut S) (x : S) :
    MulAut.toCenterQuot S α (x : S ⧸ Subgroup.center S) = ((α x : S) : S ⧸ Subgroup.center S) :=
  rfl

/-- For perfect `S`, the induced map is injective. -/
theorem MulAut.toCenterQuot_injective {S : Type*} [Group S] (hS : commutator S = ⊤) :
    Function.Injective (MulAut.toCenterQuot S) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  have hc : ∀ x : S, x⁻¹ * α x ∈ Subgroup.center S := by
    intro x
    have h := congrArg (fun f : MulAut (S ⧸ Subgroup.center S) => f (x : S ⧸ Subgroup.center S))
      hα
    simp only [MulAut.toCenterQuot_mk] at h
    exact QuotientGroup.eq.1 h.symm
  let F : S →* Subgroup.center S :=
    { toFun := fun x => ⟨x⁻¹ * α x, hc x⟩
      map_one' := by ext; simp
      map_mul' := by
        intro x y
        ext
        have := Subgroup.mem_center_iff.1 (hc x) (y⁻¹)
        simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
        calc y⁻¹ * x⁻¹ * (α x * α y) = y⁻¹ * (x⁻¹ * α x) * α y := by simp only [mul_assoc]
          _ = (x⁻¹ * α x) * y⁻¹ * α y := by rw [this]
          _ = _ := by simp only [mul_assoc] }
  have hker : commutator S ≤ F.ker := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.1 (F b).2 (F a))
  ext x
  have : x ∈ F.ker := hker (hS ▸ Subgroup.mem_top x)
  have h2 : x⁻¹ * α x = 1 := congrArg Subtype.val this
  have : α x = x := by simpa [inv_mul_eq_iff_eq_mul] using h2
  simpa using this

/-- Inner automorphisms map onto inner automorphisms. -/
theorem MulAut.toCenterQuot_conj {S : Type*} [Group S] (x : S) :
    MulAut.toCenterQuot S (MulAut.conj x) = MulAut.conj (x : S ⧸ Subgroup.center S) := by
  ext y
  induction y using QuotientGroup.induction_on
  rfl

/-- `|Aut S : Inn S| ≤ |Aut(S/Z) : Inn(S/Z)|` for finite perfect `S`. -/
theorem index_conj_range_le_quot {S : Type*} [Group S] [Finite S] (hS : commutator S = ⊤) :
    (MulAut.conj (G := S)).range.index ≤
      (MulAut.conj (G := S ⧸ Subgroup.center S)).range.index := by
  have hinj := MulAut.toCenterQuot_injective hS
  have key : ∀ α : MulAut S, MulAut.toCenterQuot S α ∈ (MulAut.conj (G := S ⧸ Subgroup.center S)).range
      → α ∈ (MulAut.conj (G := S)).range := by
    rintro α ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨x, hinj ?_⟩
    rw [MulAut.toCenterQuot_conj, hz]
  unfold Subgroup.index
  refine Nat.card_le_card_of_injective
    (Quotient.map' (MulAut.toCenterQuot S) ?_ : MulAut S ⧸ (MulAut.conj (G := S)).range →
      MulAut (S ⧸ Subgroup.center S) ⧸ (MulAut.conj (G := S ⧸ Subgroup.center S)).range) ?_
  · intro a b h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 h
    refine MonoidHom.mem_range.2 ⟨(z : S ⧸ Subgroup.center S), ?_⟩
    rw [← MulAut.toCenterQuot_conj, hz]
    simp
  · intro a b h
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    have h' := Quotient.exact' h
    rw [QuotientGroup.leftRel_apply] at h'
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    exact key _ (by simpa using h')

/-- Transport of `|Aut : Inn|` along an isomorphism. -/
theorem index_conj_range_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (MulAut.conj (G := G)).range.index = (MulAut.conj (G := H)).range.index := by
  have h : (MulAut.conj (G := G)).range.map (MulAut.congr e).toMonoidHom =
      (MulAut.conj (G := H)).range := by
    ext β
    simp only [Subgroup.mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨e x, ?_⟩
      ext y
      simp [MulAut.congr]
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨e.symm y, rfl⟩, ?_⟩
      ext z
      simp [MulAut.congr]
  rw [← h]
  exact (Subgroup.index_map_equiv _ (MulAut.congr e)).symm

end NikolovSegal.KeyThm.T1
