module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionVertical
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairsFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionField
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.CyclePresentation
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme

set_option maxSynthPendingDepth 3

/-!
# General position of a general pair (book 6.4.5, 10.1.16): decomposition

`gen_position` (in `Leaf/General.lean`) is assembled from

* `gen_position_dim` (i): for a general pair `(s,t)` every `b ∈ closure z ∩ Z(s) ∩ Z(t)` has
  `dim closure b + 2 ≤ dim closure z` (EXTERNAL, Bertini-type / upper semicontinuity);
* `gen_position_nonmember` (ii): for a general pair and `dim closure z ≥ 1`, no nonzero binary form
  `P` of positive degree `d` has `P(t,s) ∈ L(dE)` vanishing at `z` (EXTERNAL, same type);
* `vertical_mem_formSupp` (C): a vertical codimension-one point of `k(t/s)` lies in the support of
  `div P(t,s) + dE` for some nonzero binary form `P` of positive degree (valuation theory);
* `exists_between_of_height` (T): the order-theoretic translation from dimension to a point `w`
  strictly between `z` and `b`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]

/-- (T) the translation from dimension to "a point strictly between". -/
theorem exists_between_of_height {f : X ⟶ Spec (.of k)} [IsProper f] (hX : NPVar X k f)
    {z b : X} (hb : b ∈ closure {z}) (h : height b + 2 ≤ height z) :
    ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b := by
  by_contra hno
  push Not at hno
  have hzb : z ⤳ b := specializes_iff_mem_closure.2 hb
  have hdz := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f z
  have hdb := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f b
  rw [topologicalKrullDim_closure_singleton_eq_height] at hdz hdb
  have hz' : height z = ((Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f z).toNat : ℕ∞) :=
    WithBot.coe_injective hdz
  have hb' : height b = ((Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f b).toNat : ℕ∞) :=
    WithBot.coe_injective hdb
  rw [hz', hb'] at h
  have h' : (Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f b).toNat + 2 ≤
      (Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f z).toNat := by exact_mod_cast h
  by_cases hbz : z = b
  · subst hbz; omega
  · have himm : TopologicalSpace.IsImmediateSpecialization z b :=
      ⟨hzb, hbz, fun w h1 h2 => by
        by_contra hw
        push Not at hw
        exact hw.2 (hno w h1 h2 hw.1)⟩
    have := Stacks.Chow.relativeDimension_sub_eq_one_of_isImmediateSpecialization
      (Stacks.Chow.fieldChowSituation k).isUniversallyCatenary
      (Stacks.Chow.fieldChowSituation k).dimensionFunction f himm
    omega

/-- (iii) the translation lemma: dimension condition and non-membership give general position. -/
theorem inGeneralPosition_of_conds {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) (E : Div X)
    (s t : X.functionField) (hs : letI := functionFieldAlgebra f; s ∈ L k E)
    (ht : letI := functionFieldAlgebra f; t ∈ L k E) (z : X)
    (hdim : ∀ b ∈ closure {z} ∩ pairBase E s t, height b + 2 ≤ height z)
    (hnon : letI := functionFieldAlgebra f
      1 ≤ height z → ∀ (d : ℕ) (P : MvPolynomial (Fin 2) k), 1 ≤ d → P.IsHomogeneous d →
      binEval P s t ≠ 0 → z ∉ formSupp E s t d P) :
    letI := functionFieldAlgebra f
    InGeneralPosition (algTPencil (pairField (k := k) s t)) (pairBase E s t) z := by
  letI := functionFieldAlgebra f
  haveI : IsProper f := hX.isProper
  refine ⟨fun h1 D hD hz => ?_, fun b hb => ?_⟩
  · obtain ⟨y0, -, rfl⟩ := hD
    simp only [tSupp, Set.mem_iUnion] at hz
    obtain ⟨y', hy', hzy⟩ := hz
    obtain ⟨d, P, hd, hP, hP0, hmem⟩ := vertical_mem_formSupp hX E s t hs ht y' hy'.1
    simp only [formSupp, Div.supp, Set.mem_iUnion] at hmem
    obtain ⟨y'', hy'', hyy⟩ := hmem
    exact hnon h1 d P hd hP hP0 (by
      simp only [formSupp, Div.supp, Set.mem_iUnion]
      exact ⟨y'', hy'', closure_minimal (by simpa using hyy) isClosed_closure hzy⟩)
  · exact exists_between_of_height hX hb.1 (hdim b hb)

section Gen
variable [IsIntegral X] {f : X ⟶ Spec (.of k)}

/-- (i) For a general pair `(s,t)`, `closure z ∩ Z(s) ∩ Z(t)` has codimension `≥ 2` in
`closure z`: every `b` in it has `dim closure b + 2 ≤ dim closure z`.  EXTERNAL (book 10.1.16 with
`W = ∅`).  For `z` the generic point this is the dimension clause of
`SheafModel.isZariskiOpen_goodPairs` (`Reconstruction/Package/GoodPairs.lean`,
`Mo.IsGoodPair`).  For general `z`: with `Z = closure z` (reduced, projective, `V → H⁰(Z, 𝒪(E))`
base point free) the set of pairs where this holds is Zariski open (upper semicontinuity of fibre
dimension for the proper family `{(s,t,x) : x ∈ Z, s(x)=t(x)=0} → V × V`) and nonempty (choose `s`
not vanishing identically on `Z`, then `t` outside the finitely many proper subspaces of sections
vanishing on a component of `Z ∩ Z(s)`; `k` infinite; Krull's principal ideal theorem gives
`dim ≥ r - 2` for the reverse inequality, not needed). -/
theorem gen_position_dim (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => ∀ b ∈ closure {z} ∩ pairBase E (p.1 : X.functionField) (p.2 : X.functionField),
        height b + 2 ≤ height z) :=
  gen_position_dim' hX E z

/-- (ii) For a general pair `(s,t)` and `dim closure z ≥ 1`, no binary form `P` of positive degree
`d` with `P(t,s) ≠ 0` has `z ∈ Supp(div P(t,s) + dE)` (i.e. `P(t,s) ∈ L(dE)` does not vanish
identically on `Z = closure z`).  EXTERNAL (book 6.4.5 / 10.1.16).

Intended proof.  `P(t,s)|_Z ≡ 0` for some `P` of positive degree iff the rational map
`(s : t)|_Z : Z ⇢ ℙ¹` is constant (to a closed point of `ℙ¹`) iff, over `k̄`, `s|_{Z_i}` and
`t|_{Z_i}` are proportional on *every* geometric component `Z_i` of `Z_k̄` (or both vanish there).
This is the closed condition "all `2×2` minors of `(s̄, t̄)` vanish on each `Z_i`" in the image of
`V = L(E)` in `H⁰(Z_i, 𝒪(E))` (Galois-stable, hence defined over `k`).  Its complement is nonempty
as soon as `dim Z ≥ 1`: `V` is very ample, so `V|_{Z_i}` separates points of `Z_i`, in particular
`dim V|_{Z_i} ≥ 2`; take `s, t` independent on one component.  Then `isGeneral_of_isZariskiOpen`
(`Leaf/ZariskiBridge.lean`) applies; the Zariski-openness is the same rank argument as
`SheafModel.isZariskiOpen_goodPairs` (`Reconstruction/Package/GoodPairs.lean`) transported to `Z`. -/
theorem gen_position_nonmember (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X)
    (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => 1 ≤ height z → ∀ (d : ℕ) (P : MvPolynomial (Fin 2) k), 1 ≤ d → P.IsHomogeneous d →
        binEval P (p.1 : X.functionField) (p.2 : X.functionField) ≠ 0 →
        z ∉ formSupp E (p.1 : X.functionField) (p.2 : X.functionField) d P) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  by_cases hz : 1 ≤ height z
  · haveI := hX.irreducible
    haveI : Infinite k := by
      haveI := hX.charZero
      infer_instance
    set I : X.IdealSheafData :=
      Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure ({z} : Set X)) with hI
    haveI : IsIntegral I.subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure z
    have hη : I.subschemeι.base (genericPoint I.subscheme) = z := by
      have := Stacks.Chow.genericPoint_subscheme_vanishingIdeal_closure_singleton z
      exact (congrArg I.subschemeι.base this).trans rfl
    have hdim : (1 : WithBot ℕ∞) ≤ topologicalKrullDim I.subscheme := by
      rw [Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_subscheme_vanishingIdeal_closure,
        topologicalKrullDim_closure_singleton_eq_height]
      exact_mod_cast hz
    letI := functionFieldAlgebra (I.subschemeι ≫ f)
    obtain ⟨ρ, v0, v1, h0, h1, hv⟩ := geo_core hX E I.subschemeι hdim S Mo
    refine (core_general ρ h0 h1).mono fun p hp _ d P _ hP hbin hmem => ?_
    have hP0 : P ≠ 0 := fun h => hbin (by simp [binEval, h])
    exact hp d P hP hP0 (by
      have := hv p.1 p.2 d P hP hbin (hη ▸ hmem)
      exact this)
  · exact Bertini.isGeneral_true _ fun p h => absurd h hz

/-- General pairs are in general position for a given point (book 6.4.5, 10.1.16). -/
theorem gen_position' [IsLocallyNoetherian X] (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X)
    (E : Div X) (z : X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := L k E × L k E)
      (fun p => InGeneralPosition
        (algTPencil (pairField (k := k) (p.1 : X.functionField) (p.2 : X.functionField)))
        (pairBase E (p.1 : X.functionField) (p.2 : X.functionField)) z) := by
  letI := functionFieldAlgebra f
  intro S Mo
  haveI := Mo.toSheafModel.finiteDimensional
  exact ((gen_position_dim hX hdim E z S Mo).and (gen_position_nonmember hX hdim E z S Mo)).mono
    fun p hp => inGeneralPosition_of_conds hX E _ _ p.1.2 p.2.2 z hp.1 hp.2

end Gen

end KLOS.HP647.Leaf

end
