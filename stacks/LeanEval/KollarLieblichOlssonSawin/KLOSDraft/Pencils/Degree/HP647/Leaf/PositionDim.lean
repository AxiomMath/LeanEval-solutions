module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionNonempty
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.ZariskiBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# `gen_position_dim`: assembly

For a general pair `(s,t) ∈ L(E)²`, every `b ∈ closure z ∩ Z(s) ∩ Z(t)` has `height b + 2 ≤ height z`.

* openness: `isZariskiOpen_dim_add_two_le` (`Leaf/PositionFamily.lean`, upper semicontinuity of
  fibre dimension for the proper pair family over the closed subscheme `closure z`);
* nonemptiness: `exists_good_pair` (`Leaf/PositionNonempty.lean`);
* the translation between dimension and heights: `Leaf/PositionTop.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

theorem isZariskiOpen_fst_ne_zero {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] : IsZariskiOpen (k := k) {p : W × W | p.1 ≠ 0} := by
  have : {p : W × W | p.1 ≠ 0} = ⋃ i, {p : W × W |
      ((Module.finBasis k W).coord i ∘ₗ LinearMap.fst k W W) p ≠ 0} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_fst, Module.Basis.coord_apply]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      exact h ((Module.finBasis k W).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => by simpa using hcon i))
    · rintro ⟨i, hi⟩ h
      simp [h] at hi
  rw [this]
  exact IsZariskiOpen.iUnion fun i => isZariskiOpen_ne_zero _

theorem isZariskiOpen_snd_ne_zero {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] : IsZariskiOpen (k := k) {p : W × W | p.2 ≠ 0} := by
  have : {p : W × W | p.2 ≠ 0} = ⋃ i, {p : W × W |
      ((Module.finBasis k W).coord i ∘ₗ LinearMap.snd k W W) p ≠ 0} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_snd, Module.Basis.coord_apply]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      exact h ((Module.finBasis k W).repr.map_eq_zero_iff.1 (Finsupp.ext fun i => by simpa using hcon i))
    · rintro ⟨i, hi⟩ h
      simp [h] at hi
  rw [this]
  exact IsZariskiOpen.iUnion fun i => isZariskiOpen_ne_zero _

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem gen_position_dim' (hX : NPVar X k f) (E : Div X) (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => ∀ b ∈ closure {z} ∩ pairBase E (p.1 : X.functionField) (p.2 : X.functionField),
        height b + 2 ≤ height z) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  let A : TopologicalSpace.Closeds X := ⟨closure {z}, isClosed_closure⟩
  have hO := isZariskiOpen_dim_add_two_le Mo.toSheafModel A (height z : WithBot ℕ∞)
  have hOpen := (hO.inter isZariskiOpen_fst_ne_zero).inter isZariskiOpen_snd_ne_zero
  have hsupp : ∀ g : L k E, g ≠ 0 →
      ((zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e g)).support : Set X) =
        (divisorOf (g : X.functionField) + E).supp := fun g hg => by
    rw [Mo.toSheafModel.support_eq g hg]
  obtain ⟨s, t, hs, ht, hst⟩ := exists_good_pair hX E z S Mo
  have hne : ({p : L k E × L k E | topologicalKrullDim ↥((A : Set X) ∩
        ((zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e p.1)).support : Set X) ∩
        ((zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e p.2)).support : Set X)) + 2 ≤
        (height z : WithBot ℕ∞)} ∩ {p : L k E × L k E | p.1 ≠ 0} ∩
        {p : L k E × L k E | p.2 ≠ 0}).Nonempty := by
    refine ⟨(s, t), ⟨?_, hs⟩, ht⟩
    show topologicalKrullDim ↥((A : Set X) ∩ _ ∩ _) + 2 ≤ _
    rw [hsupp s hs, hsupp t ht]
    refine dim_add_two_le_of_height_add_two_le z ?_ ?_
    · exact (isClosed_closure.inter (Mo.toSheafModel.support_eq s hs ▸ TopologicalSpace.Closeds.isClosed _)).inter
        (Mo.toSheafModel.support_eq t ht ▸ TopologicalSpace.Closeds.isClosed _)
    · intro b hb
      exact hst b ⟨hb.1.1, hb.1.2, hb.2⟩
  refine (isGeneral_of_isZariskiOpen hOpen hne).mono fun p hp b hb => ?_
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  have hF : IsClosed ((A : Set X) ∩
      ((zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e p.1)).support : Set X) ∩
      ((zeroScheme X Mo.toSheafModel.M (Mo.toSheafModel.e p.2)).support : Set X)) :=
    (A.isClosed.inter (TopologicalSpace.Closeds.isClosed _)).inter (TopologicalSpace.Closeds.isClosed _)
  have hd := height_add_two_le_of_dim_add_two_le z hp1 hF
  refine hd b ⟨⟨hb.1, ?_⟩, ?_⟩
  · rw [hsupp _ hp2]; exact hb.2.1
  · rw [hsupp _ hp3]; exact hb.2.2

end KLOS.HP647.Leaf

end
