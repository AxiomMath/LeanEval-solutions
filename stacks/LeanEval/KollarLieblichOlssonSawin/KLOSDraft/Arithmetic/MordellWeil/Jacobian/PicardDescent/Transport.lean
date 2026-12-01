module

public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.DescentTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.SitePullbackContainment

set_option maxSynthPendingDepth 3

/-!
# Descent transports restricted to test schemes of a big fppf site

`AlgebraicGeometry.DescentTransport` of StacksDraft asks for the operation `move` on every test
object of `Over S`.  The operation coming from a sheaf on a big fppf site is only defined on test
schemes of the site.  Everything used to build a descent datum from a transport only evaluates
`move` on the iterated binary products of `V` and `X`, so a transport defined on the test schemes
of the site suffices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable (B : BigFppfSite.{u}) {S : Scheme.{u}}

/-- The test schemes: objects of `Over S` whose underlying scheme lies below the cutoff. -/
abbrev IsTest (T : Over S) : Prop := B.Contains T.left

instance isTest_prod (X Y : Over S) [Fact (IsTest B X)] [Fact (IsTest B Y)] :
    Fact (IsTest B (X ⨯ Y)) :=
  ⟨B.contains_prod_left X Y Fact.out Fact.out⟩

/-- A descent transport on the test schemes of a site. -/
structure DescentTransportB {V X : Over S} (p : V ⟶ X) where
  move : ∀ {T : Over S} [Fact (IsTest B T)], (T ⟶ V) → (T ⟶ X) → (T ⟶ V)
  base : ∀ {T : Over S} [Fact (IsTest B T)] (a : T ⟶ V) (b : T ⟶ X), move a b ≫ p = b
  refl : ∀ {T : Over S} [Fact (IsTest B T)] (a : T ⟶ V), move a (a ≫ p) = a
  trans : ∀ {T : Over S} [Fact (IsTest B T)] (a : T ⟶ V) (b c : T ⟶ X),
    move (move a b) c = move a c
  naturality : ∀ {T T' : Over S} [Fact (IsTest B T)] [Fact (IsTest B T')] (f : T' ⟶ T)
    (a : T ⟶ V) (b : T ⟶ X), f ≫ move a b = move (f ≫ a) (f ≫ b)

variable {B}

/-- The gluing isomorphism of a transport. -/
def transportGluingB {V X : Over S} [Fact (IsTest B V)] [Fact (IsTest B X)] {p : V ⟶ X}
    (d : DescentTransportB B p) : V ⨯ X ≅ X ⨯ V where
  hom := prod.lift (prod.fst ≫ p) (d.move prod.fst prod.snd)
  inv := prod.lift (d.move prod.snd prod.fst) (prod.snd ≫ p)
  hom_inv_id := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, d.naturality, prod.lift_snd]
      rw [d.trans, d.refl]
      simp
    · simp [d.base]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [d.base]
    · simp only [Category.assoc, prod.lift_snd, d.naturality, prod.lift_fst]
      rw [d.trans, d.refl]
      simp

/-- The descent datum of a transport. -/
def transportDescentDataB {X : Scheme.{u}} (f : X ⟶ S) (W : Over X)
    [Fact (IsTest B ((Over.map f).obj W))] [Fact (IsTest B (Over.mk f))]
    (d : DescentTransportB B (structureMap f W)) :
    DescentDatum f where
  obj _ := W
  gluing _ _ := Over.isoMk (transportGluingB d) (by
    apply prod.hom_ext <;> simp [transportGluingB, d.base])
  cocycle _ _ _ := by
    apply prod.hom_ext
    · apply prod.hom_ext <;>
        simp [transportGluingB, prodMapLastTwo, prodMapFirstThird,
          d.base, d.naturality]
    · simp [transportGluingB, prodMapLastTwo, prodMapFirstThird,
        d.base, d.naturality, d.trans]

/-- The gluing action of the descent datum of a transport is the transport. -/
lemma transportDescentDataB_act {X : Scheme.{u}} (f : X ⟶ S) (W : Over X)
    [Fact (IsTest B ((Over.map f).obj W))] [Fact (IsTest B (Over.mk f))]
    (d : DescentTransportB B (structureMap f W)) {T : Over S} [Fact (IsTest B T)]
    (v : T ⟶ (Over.map f).obj W) (x : T ⟶ Over.mk f) :
    DescentDatum.act (transportDescentDataB f W d) v x = d.move v x := by
  show prod.lift v x ≫ (transportGluingB d).hom ≫ prod.snd = d.move v x
  show prod.lift v x ≫
    prod.lift (prod.fst ≫ structureMap f W) (d.move prod.fst prod.snd) ≫ prod.snd = d.move v x
  rw [prod.lift_snd, d.naturality, prod.lift_fst, prod.lift_snd]

end KLOS.MordellWeil.Jacobian.PicDescent

end
