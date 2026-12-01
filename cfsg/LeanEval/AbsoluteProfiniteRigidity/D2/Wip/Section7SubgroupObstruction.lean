module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationConsequences
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiSurjectionReduction
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

open Group

namespace Submission.Section7SubgroupObstruction

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open Submission.BianchiPresentationGenerators

noncomputable section

/-- A nontrivial finite commutative quotient whose order is not three is a
new finite quotient for a subgroup of the Eisenstein Bianchi group.  The
ambient presentation permits only commutative quotients of orders one and
three. -/
theorem hasNewFiniteQuotient_of_finite_commutative_quotient
    (L : Subgroup PSL3) {Q : Type} [CommGroup Q] [Finite Q]
    [Nontrivial Q] (q : L →* Q) (hq : Function.Surjective q)
    (hcard : Nat.card Q ≠ 3) :
    HasNewFiniteQuotient L := by
  refine ⟨FiniteGrp.of Q, ⟨q, hq⟩, ?_⟩
  change ∀ r : PSL3 →* Q, ¬ Function.Surjective r
  intro r hr
  rcases commutative_quotient_natCard
      bianchi_relators bianchi_generators r hr with hone | hthree
  · have hsub : Subsingleton Q :=
      (Nat.card_eq_one_iff_unique.mp hone).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne Q
    exact hab (hsub.elim a b)
  · exact hcard hthree

/-- Every infinite finitely generated commutative group has a quotient of
order two, obtained from a positive-rank free summand in the structure
theorem for finitely generated abelian groups. -/
theorem exists_surjective_zmodTwo_of_fg_infinite_commGroup
    (A : Type*) [CommGroup A] [Group.FG A] [Infinite A] :
    ∃ q : A →* Multiplicative (ZMod 2), Function.Surjective q := by
  obtain ⟨n, ι, hι, p, hp, exponents, ⟨e⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod (Additive A)
  letI : Fintype ι := hι
  have hn : n ≠ 0 := by
    intro hn
    subst n
    letI : Subsingleton (Fin 0 →₀ ℤ) := inferInstance
    letI : Finite (Fin 0 →₀ ℤ) := Finite.of_subsingleton
    letI (j : ι) : NeZero (p j ^ exponents j) :=
      ⟨pow_ne_zero _ (hp j).ne_zero⟩
    letI : Finite
        (DirectSum ι (fun j ↦ ZMod (p j ^ exponents j))) :=
      Finite.of_injective
        (fun a : DirectSum ι (fun j ↦ ZMod (p j ^ exponents j)) ↦
          fun j ↦ a j)
        (by
          intro a b hab
          ext j
          exact congrFun hab j)
    letI : Finite (Additive A) := Finite.of_injective e e.injective
    exact Infinite.not_finite (inferInstance : Finite (Additive A))
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let coordinate :
      ((Fin n →₀ ℤ) ×
        DirectSum ι (fun j ↦ ZMod (p j ^ exponents j))) →+ ℤ :=
    { toFun := fun a ↦ a.1 i
      map_zero' := by simp
      map_add' := by intro a b; simp }
  let qAdd : Additive A →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp
      (coordinate.comp e.toAddMonoidHom)
  have hqAdd : Function.Surjective qAdd := by
    intro y
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective y
    let v : Fin n →₀ ℤ := Finsupp.single i z
    refine ⟨e.symm (v, 0), ?_⟩
    simp only [qAdd, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [show e.toAddMonoidHom (e.symm (v, 0)) = (v, 0) by
      exact e.apply_symm_apply (v, 0)]
    change ((v i : ℤ) : ZMod 2) = y
    simpa only [v, Finsupp.single_eq_same] using hz
  let q : A →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicativeRight qAdd
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hqAdd y.toAdd
    refine ⟨x.toMul, ?_⟩
    change Multiplicative.ofAdd (qAdd x) = y
    simpa using congrArg Multiplicative.ofAdd hx
  exact ⟨q, hq⟩

/-- Every finitely generated infinite commutative subgroup already has a new
finite quotient: its positive-rank free abelian factor maps onto the group of
order two, while the Bianchi presentation has no such commutative quotient. -/
theorem hasNewFiniteQuotient_of_infinite_commutative
    (L : Subgroup PSL3) [Group.FG L] [Infinite L]
    [IsMulCommutative L] : HasNewFiniteQuotient L := by
  letI : CommGroup L := IsMulCommutative.instCommGroup
  obtain ⟨q, hq⟩ :=
    exists_surjective_zmodTwo_of_fg_infinite_commGroup L
  apply hasNewFiniteQuotient_of_finite_commutative_quotient L q hq
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    calc
      Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
        (Nat.card_congr Multiplicative.ofAdd).symm
      _ = 2 := Nat.card_zmod 2
  omega

/-- The same obstruction applies to a noncommutative subgroup whenever its
abelianization is infinite.  Finite generation forces a positive-rank free
abelian factor, hence a quotient of order two, which the ambient Eisenstein
Bianchi group cannot have. -/
theorem hasNewFiniteQuotient_of_infinite_abelianization
    (L : Subgroup PSL3) [Group.FG L]
    [Infinite (Abelianization L)] : HasNewFiniteQuotient L := by
  have hof : Function.Surjective (Abelianization.of :
      L → Abelianization L) := by
    exact QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization L) :=
    Group.fg_of_surjective hof
  obtain ⟨q, hq⟩ :=
    exists_surjective_zmodTwo_of_fg_infinite_commGroup
      (Abelianization L)
  apply hasNewFiniteQuotient_of_finite_commutative_quotient L
    (q.comp Abelianization.of) (hq.comp hof)
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    calc
      Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
        (Nat.card_congr Multiplicative.ofAdd).symm
      _ = 2 := Nat.card_zmod 2
  omega

/-- A noncommutative subgroup is also obstructed whenever its finite
abelianization is nontrivial and has order other than three. -/
theorem hasNewFiniteQuotient_of_finite_abelianization
    (L : Subgroup PSL3) [Finite (Abelianization L)]
    [Nontrivial (Abelianization L)]
    (hcard : Nat.card (Abelianization L) ≠ 3) :
    HasNewFiniteQuotient L := by
  have hof : Function.Surjective (Abelianization.of :
      L → Abelianization L) := by
    exact QuotientGroup.mk_surjective
  exact hasNewFiniteQuotient_of_finite_commutative_quotient
    L Abelianization.of hof hcard

/-- Unified noncommutative class split: apart from the two exceptional
abelianizations (the trivial group and the group of order three), a finitely
generated subgroup has a new finite quotient. -/
theorem hasNewFiniteQuotient_of_nonexceptional_abelianization
    (L : Subgroup PSL3) [Group.FG L]
    [Nontrivial (Abelianization L)]
    (hcard : Nat.card (Abelianization L) ≠ 3) :
    HasNewFiniteQuotient L := by
  rcases finite_or_infinite (Abelianization L) with hfinite | hinfinite
  · letI : Finite (Abelianization L) := hfinite
    exact hasNewFiniteQuotient_of_finite_abelianization L hcard
  · letI : Infinite (Abelianization L) := hinfinite
    exact hasNewFiniteQuotient_of_infinite_abelianization L

end

end Submission.Section7SubgroupObstruction
