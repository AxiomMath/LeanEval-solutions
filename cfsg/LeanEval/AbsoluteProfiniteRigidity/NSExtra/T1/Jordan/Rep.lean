module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Jordan.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Jordan's theorem for faithful unitary representations of finite groups

The bound `J` depends only on the dimension: we transport everything to
`EuclideanSpace ℂ (Fin d)` and pull the abelian normal subgroup back along the representation.

Blueprint node: T1, input `Jordan` (`BLUEPRINT.md`, section "NS and the T1 overlay"); used by `Quasirandom.lean`.

Reference: C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*, J. reine angew. Math. 84 (1878); Curtis–Reiner, *Representation theory of finite groups and associative algebras*, §36; our own development, no external source copied.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.Jordan

universe u

/-- Conjugation by a linear isometry equivalence, as an isomorphism of unitary groups. -/
def conjIso {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (e : E ≃ₗᵢ[ℂ] E') :
    (E ≃ₗᵢ[ℂ] E) ≃* (E' ≃ₗᵢ[ℂ] E') where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' g h := by ext; simp [LinearIsometryEquiv.coe_mul]

/-- Pulling back an abelian normal subgroup of the image along an injective homomorphism. -/
lemma exists_abelian_normal_of_injective {G K : Type*} [Group G] [Group K] (φ : G →* K)
    (hφ : Function.Injective φ) {J : ℕ} {A : Subgroup K} (hAH : A ≤ φ.range)
    (hN : (A.subgroupOf φ.range).Normal) (hC : IsMulCommutative A)
    (hJ : (A.subgroupOf φ.range).index ≤ J) :
    ∃ A' : Subgroup G, A'.Normal ∧ IsMulCommutative A' ∧ A'.index ≤ J := by
  have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have hinj : Function.Injective φ.rangeRestrict := fun x y h => hφ (congrArg Subtype.val h)
  refine ⟨(A.subgroupOf φ.range).comap φ.rangeRestrict, hN.comap _, ⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · apply Subtype.ext
    apply hinj
    have ha : φ a.1 ∈ A := a.2
    have hb : φ b.1 ∈ A := b.2
    have := hC.is_comm.comm ⟨φ a.1, ha⟩ ⟨φ b.1, hb⟩
    have h2 := congrArg Subtype.val this
    apply Subtype.ext
    simpa using h2
  · rw [Subgroup.index_comap_of_surjective _ hsurj]; exact hJ

/-- Jordan's theorem for finite groups with a faithful unitary representation on
`EuclideanSpace ℂ (Fin d)`. -/
theorem exists_abelian_normal_index_le_euclidean (d : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ (G : Type) [Group G] [Finite G]
      (ρ : G →* (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      Function.Injective ρ → ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ J := by
  obtain ⟨J, hJ, h⟩ := exists_abelian_normal_index_le_unitary (E := EuclideanSpace ℂ (Fin d))
  refine ⟨J, hJ, fun G _ _ ρ hρ => ?_⟩
  obtain ⟨A, hAH, hN, hC, hI⟩ := h ρ.range (Finite.of_surjective _ ρ.rangeRestrict_surjective)
  exact exists_abelian_normal_of_injective ρ hρ hAH hN hC hI

/-- **Jordan's theorem for finite unitary groups, dimension-uniform version.** -/
theorem exists_abelian_normal_index_le_rep (d : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E], Module.finrank ℂ E = d →
      ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (E ≃ₗᵢ[ℂ] E)), Function.Injective ρ →
        ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ J := by
  obtain ⟨J, hJ, h⟩ := exists_abelian_normal_index_le_euclidean d
  refine ⟨J, hJ, fun E _ _ _ hd G _ _ ρ hρ => ?_⟩
  subst hd
  let e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := (stdOrthonormalBasis ℂ E).repr
  exact h G ((conjIso e).toMonoidHom.comp ρ) ((conjIso e).injective.comp hρ)

end NikolovSegal.KeyThm.T1.Jordan
