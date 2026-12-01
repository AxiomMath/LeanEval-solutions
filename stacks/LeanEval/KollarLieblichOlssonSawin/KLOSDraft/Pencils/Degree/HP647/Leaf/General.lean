module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Prod
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LinAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Prime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Position
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsFamily

set_option maxSynthPendingDepth 3

/-!
# Step B1 of book 6.4.7: a general pair of sections of a very ample `E` (cluster P-deg)

For a very ample model `Mo : VeryAmpleModel S E` and `dim X ≥ 2`, the following conditions on a pair
`(s, t) ∈ L(E) × L(E)` each hold for a *general* pair (`KLOS.Bertini.IsGeneral`, i.e. outside the
zero set of a nonzero polynomial in the coordinates):

* `gen_linearIndependent`: `s, t` linearly independent (`dim L(E) ≥ 3`);
* `gen_prime`: a general section `t` has `div t + E = [y₀]` a single prime divisor of multiplicity
  one with `y₀` geometrically integral (Bertini 10.1.15 geometric form
  `Step.isGeneral_geometrically_irreducible_locus` for the mobile system `L(E)` of image dimension
  `≥ 2` (`imageDimGE_of_ample`) + general members are geometrically reduced
  (`VeryAmpleModel.exists_open_reduced`) + `reduced_quotient_iff`/`isReducedMember_iff_charts`);
* mobility and non-compositeness: from `gen_prime` (for `s` and for `t`) and
  `gen_linearIndependent` via `mobile_of_prime`, `relClosed_of_prime` (assembly);
* `gen_position z`: general position for a point `z` (book 6.4.5): `closure z` lies in no fibre
  when positive dimensional (very ample: a general projection to `ℙ¹` is non-constant on every
  positive dimensional subvariety), and `closure z ∩ Z(s) ∩ Z(t)` has codimension `≥ 2` in
  `closure z` (book 10.1.16 with `W = ∅`).

`exists_pair_general'` assembles them (`IsGeneral.and`, `IsGeneral.forall_finite`,
`IsGeneral.exists`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- General pairs are linearly independent. -/
theorem gen_linearIndependent (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => LinearIndependent k ![(p.1 : X.functionField), (p.2 : X.functionField)]) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  exact isGeneral_linearIndependent_pair_map (Submodule.subtype (L k E))
    Subtype.val_injective (by have := Mo.three_le_finrank hdim; omega)

/-- A general section `t ∈ L(E)` has `div t + E = [y₀]`, `y₀` a geometrically integral prime divisor
(general member of a mobile system of image dimension `≥ 2`: geometrically irreducible; and
geometrically reduced; both open dense conditions). -/
theorem gen_prime (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E)
      (fun t => ∃ y₀ : CodimOne X, divisorOf (t : X.functionField) + E = Div.ofSet {y₀} ∧
        IsGeomIntegralDiv f y₀) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  have h := gen_prime_core hX hdim E S Mo ⊤ (ratioTrdeg_top hX hdim E S Mo)
    (Bertini.IsGeneral.of_linearEquiv (Submodule.topEquiv (R := k) (M := L k E))
      (isGeneral_mult_top hX E S Mo))
  exact Bertini.IsGeneral.of_linearEquiv (Submodule.topEquiv (R := k) (M := L k E)).symm h

/-- General pairs are in general position for a given point (book 6.4.5, 10.1.16). -/
theorem gen_position (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => InGeneralPosition
        (algTPencil (pairField (k := k) (p.1 : X.functionField) (p.2 : X.functionField)))
        (pairBase E (p.1 : X.functionField) (p.2 : X.functionField)) z) :=
  gen_position' hX hdim E z

/-- **Step B1** (assembly). -/
theorem exists_pair_general' (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X)
    (Z : Finset X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    ∃ s t : X.functionField, IsPair k E s t ∧ ∀ z ∈ Z,
      InGeneralPosition (algTPencil (pairField (k := k) s t)) (pairBase E s t) z := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsProper f := hX.isProper
  have h := ((gen_linearIndependent hX hdim E S Mo).and
    ((isGeneral_comp_fst (W := L k E) (gen_prime hX hdim E S Mo)).and
      (isGeneral_comp_snd (V := L k E) (gen_prime hX hdim E S Mo)))).and
    (Bertini.IsGeneral.forall_finite (ι := Z) fun z => gen_position hX hdim E z.1 S Mo)
  obtain ⟨p, ⟨hli, ⟨y₁, h1, -⟩, ⟨y₂, h2, hg2⟩⟩, hz⟩ := h.exists
  have hmob := mobile_of_prime hX E p.1 p.2 hli y₁ y₂ h1 h2
  have hrc := relClosed_of_prime hX E p.1 p.2 hli hmob p.1.2 p.2.2 y₂ h2 hg2
  exact ⟨p.1, p.2, ⟨p.1.2, p.2.2, hli, hmob, hrc⟩, fun z hz' => hz ⟨z, hz'⟩⟩

end KLOS.HP647.Leaf

end
