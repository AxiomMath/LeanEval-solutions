module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafEGeo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Connected
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusDescentFiniteType

set_option maxSynthPendingDepth 3

/-!
# Step E: connectedness of the cut locus

For a proper normal `K`-scheme `Y` with ample `L`, the locus `tupleLocus g L s` cut out by `n - 1`
general sections of `|V_m(P)|` is geometrically connected (Bertini connectedness). Also contains
support lemmas for finite suprema of ideal sheaves, the cut locus, and lifting through reduced
subschemes.

## Main results
* `KLOS.Link.Res.mem_support_finset_sup` : membership in the support of a finite supremum.
* `KLOS.Link.Res.support_cut_tupleLocus` : the support of the cut ideal is the tuple locus.
* `KLOS.Link.Res.range_redSubι_of_closed'` : the reduced subscheme of a closed set has range that
  set.
* `KLOS.Link.Res.exists_lift_subscheme` : a morphism from a reduced scheme factors through an
  ideal sheaf subscheme if it kills the ideal.
* `KLOS.Link.Res.geomConn_tupleLocus` : geometric connectedness of the tuple locus.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K))
  (L : Y.Modules) [IsInvertibleModule Y L]

theorem mem_support_finset_sup {ι : Type*} (t : Finset ι) (Z : ι → Y.IdealSheafData) (x : Y) :
    x ∈ (t.sup Z).support ↔ ∀ i ∈ t, x ∈ (Z i).support := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.support_bot]; exact trivial
  | insert a t ha ih =>
    simp only [Finset.sup_insert, Scheme.IdealSheafData.support_sup, Finset.mem_insert,
      forall_eq_or_imp, ← ih]
    exact Iff.rfl

theorem support_cut_tupleLocus {c : ℕ} {P : Set Y} {m : ℤ} (s : Fin c → VP g L P m) :
    ((cut ⊥ (fun _ : Fin c => tensorPowModule Y L m) (fun i => sec (s i))).support : Set Y) =
      tupleLocus g L s := by
  ext x
  simp only [cut, tupleLocus, zeroLocus, Set.mem_iInter, bot_sup_eq, SetLike.mem_coe]
  rw [mem_support_finset_sup]
  simp only [Finset.mem_univ, forall_true_left]
  exact Iff.rfl

theorem range_redSubι_of_closed' {W : Set Y} (hW : IsClosed W) : Set.range (redSubι W) = W := by
  show Set.range (redIdeal W).subschemeι = W
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact (Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans hW.closure_eq

theorem exists_lift_subscheme {Y' : Scheme.{u}} [IsReduced Y'] (j : Y' ⟶ Y) (I : Y.IdealSheafData)
    (h : Set.range j ⊆ I.support) : ∃ j' : Y' ⟶ I.subscheme, j' ≫ I.subschemeι = j := by
  have hker : I.subschemeι.ker ≤ j.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact TopologicalSpace.Closeds.closure_le.2 h
  exact ⟨IsClosedImmersion.lift I.subschemeι j hker, IsClosedImmersion.lift_fac _ _ _⟩

theorem geomConn_tupleLocus {n : ℕ} (hY : NPVar Y K g) (hdim : topologicalKrullDim Y = n)
    (hL : Scheme.Modules.IsAmple Y L) (P : Set Y) {m : ℤ} (hm : 1 ≤ m)
    (s : Fin (n - 1) → VP g L P m) (hn : 2 ≤ n)
    (hdimW : topologicalKrullDim (tupleLocus g L s) = ((n - (n - 1) : ℕ) : WithBot ℕ∞)) :
    GeometricallyConnected (redSubι (tupleLocus g L s) ≫ g) := by
  haveI := hY.charZero
  haveI := hY.isProper
  haveI := isNormal_of_isNormalScheme hY.normal
  have hgi := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hY
  set I := cut ⊥ (fun _ : Fin (n - 1) => tensorPowModule Y L m) (fun i => sec (s i)) with hI
  have hsupp : ((I.support : Set Y)) = tupleLocus g L s := support_cut_tupleLocus g L s
  have hWc : IsClosed (tupleLocus g L s) := hsupp ▸ I.support.isClosed
  have hamp : ∀ _ : Fin (n - 1), Scheme.Modules.IsAmple Y (tensorPowModule Y L m) := by
    intro _
    have h0 := (Stacks.AmpleBridge.isAmple_iff_isAmple Y L).2 hL
    have := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := Y) L m.toNat
      (by omega) h0
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact (Stacks.AmpleBridge.isAmple_iff_isAmple Y _).1 this
  have hdI : topologicalKrullDim I.subscheme = ((n - (n - 1) : ℕ) : WithBot ℕ∞) := by
    rw [Bertini.Tuple.topologicalKrullDim_support_subscheme, hsupp, hdimW]
  have h1 : n - (n - 1) = 1 := by omega
  have hconn := Bertini.geometricallyConnected_of_ample_sci g hgi
    (L := fun _ : Fin (n - 1) => tensorPowModule Y L m) hamp (fun i => sec (s i))
    (by rw [hdI, h1]; exact_mod_cast Nat.one_pos)
    (by rw [hdI, hdim, h1]; norm_cast; omega)
  obtain ⟨j', hj'⟩ := exists_lift_subscheme (redSubι (tupleLocus g L s)) I (by
    rw [range_redSubι_of_closed' hWc]; exact hsupp.symm.subset)
  haveI : IsClosedImmersion (redSubι (tupleLocus g L s)) :=
    inferInstanceAs (IsClosedImmersion (redIdeal _).subschemeι)
  haveI : IsClosedImmersion j' := by
    haveI : IsClosedImmersion (j' ≫ I.subschemeι) := by rw [hj']; infer_instance
    exact IsClosedImmersion.of_comp j' I.subschemeι
  haveI : Surjective j' := by
    refine ⟨fun y => ?_⟩
    have hy : I.subschemeι y ∈ Set.range (redSubι (tupleLocus g L s)) := by
      rw [range_redSubι_of_closed' hWc, ← hsupp, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hy
    refine ⟨w, I.subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← hw, ← hj']; rfl
  have := geometricallyConnected_comp_of_isClosedImmersion j' (I.subschemeι ≫ g)
  rwa [← Category.assoc, hj'] at this

end KLOS.Link.Res

end
