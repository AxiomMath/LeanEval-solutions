module

public import LeanEval.Ore.Sporadic.Fusion.Main
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Fusion: transport along equivariant bijections

Fixed-point counts of `g` on `G ⧸ K` agree with those on any transitive `G`-set `X` having a point
with stabiliser `K`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G] {K : Subgroup G} {X : Type*} [MulAction G X]

/-- Fixed points of `g` agree along a `G`-equivariant bijection `G ⧸ K ≃ X`. -/
theorem card_fix_eq_of_equivariant_equiv (e : G ⧸ K ≃ X) (he : ∀ (g : G) q, e (g • q) = g • e q)
    (g : G) : Nat.card {q : G ⧸ K // g • q = q} = Nat.card {x : X // g • x = x} :=
  Nat.card_congr (e.subtypeEquiv fun q => by
    rw [← he]; exact e.apply_eq_iff_eq.symm)

/-- A transitive `G`-set with a point of stabiliser `K` is `G ⧸ K` as a `G`-set. -/
theorem exists_equivariant_equiv_of_stabilizer [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) :
    ∃ e : G ⧸ K ≃ X, ∀ (g : G) q, e (g • q) = g • e q := by
  subst hK
  let e : G ⧸ MulAction.stabilizer G x₀ ≃ X :=
    (MulAction.orbitEquivQuotientStabilizer G x₀).symm.trans
      (Equiv.subtypeUnivEquiv (p := (· ∈ MulAction.orbit G x₀))
        fun x => by
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
          exact ⟨g, hg⟩)
  refine ⟨e, fun g q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H a =>
    simp [e, MulAction.orbitEquivQuotientStabilizer_symm_apply, mul_smul]

/-- Fixed points on `G ⧸ K` and on a transitive `G`-set `X` with a point of stabiliser `K`. -/
theorem card_fix_quotient_eq_card_fix [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) (g : G) :
    Nat.card {q : G ⧸ K // g • q = q} = Nat.card {x : X // g • x = x} := by
  obtain ⟨e, he⟩ := exists_equivariant_equiv_of_stabilizer x₀ hK
  exact card_fix_eq_of_equivariant_equiv e he g

end CFSG.LeanEval.Ore
