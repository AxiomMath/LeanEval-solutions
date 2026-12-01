module

public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.SingLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Regular.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Regular points are factorial for Weil divisors (wiring)

At a regular point `x` the local ring `𝒪_{X,x}` is a UFD (`isUFD_local_of_regular`, EXTERNAL:
Auslander–Buchsbaum), so each codimension-one point `y ⤳ x` is cut out by a prime element `π_y`
(`exists_uniformizer`); then `f = ∏ π_y ^ D y` has `ord_y f = D y`
(`isCartierAt_of_isRegPt'`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NCP

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- **EXTERNAL** (Auslander–Buchsbaum): a regular local ring is a UFD. -/
theorem isUFD_local_of_regular (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R] :
    UniqueFactorizationMonoid R :=
  IsRegularLocalRing.uniqueFactorizationMonoid R

/-- At a regular point, each codimension-one generization `y` has a "uniformizer": a rational
function (the image of a generator of the height-one prime `P_y ⊂ 𝒪_{X,x}`) of order `1` at `y`
and order `0` at every other codimension-one generization of `x`. -/
theorem exists_uniformizer {x : X} (hx : IsRegPt x) (y : CodimOne X) (hy : x ∈ closure {y.1}) :
    ∃ g : X.functionField, g ≠ 0 ∧ X.ord g y.1 = 1 ∧
      ∀ y' : CodimOne X, x ∈ closure {y'.1} → y' ≠ y → X.ord g y'.1 = 0 := by
  have h : y.1 ⤳ x := specializes_iff_mem_closure.2 hy
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := hx
  haveI := isUFD_local_of_regular (X.presheaf.stalk x)
  have hq1 : (qid h).height = 1 := qid_height h y.2
  haveI : (qid h).IsPrime := inferInstance
  obtain ⟨π, hπ⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq1
  have hq : qid h = Ideal.span {π} := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact (Ideal.ne_bot_of_height_eq_one hq1) (by simpa using hq)
  have hinj := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  refine ⟨algebraMap (X.presheaf.stalk x) X.functionField π,
    (map_ne_zero_iff _ hinj).2 hπ0, ord_eq_one_of_qid_span h y.2 hπ0 hq, fun y' hy' hne => ?_⟩
  have h' : y'.1 ⤳ x := specializes_iff_mem_closure.2 hy'
  have hnot : π ∉ qid h' := by
    intro hmem
    have hle : qid h ≤ qid h' := by
      rw [hq, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    have hq1' : (qid h').height = 1 := qid_height h' y'.2
    have heq : qid h = qid h' := by
      by_contra hne'
      have hlt : qid h < qid h' := lt_of_le_of_ne hle hne'
      haveI : (qid h').IsPrime := inferInstance
      haveI : (qid h).FiniteHeight := by simp [Ideal.finiteHeight_iff, hq1]
      have := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
      rw [hq1, hq1'] at this
      exact lt_irrefl _ this
    exact hne (Subtype.ext (qid_injective h' h heq.symm))
  have hne0 : phi h' π ≠ 0 := fun h0 => hπ0 (phi_injective h' (by simpa using h0))
  apply ord_eq_zero_of_isUnitAt
  rw [← alg_phi h' π, isUnitAt_algebraMap_iff hne0]
  exact (isUnit_phi_iff h' π).2 hnot

theorem ord_zpow' {g : X.functionField} (hg : g ≠ 0) (n : ℤ) (y : X) :
    X.ord (g ^ n) y = n * X.ord g y := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using ord_pow' hg m y
  · have : g ^ (-(m : ℤ)) = (g ^ m)⁻¹ := by simp [zpow_neg]
    rw [this, ord_inv (pow_ne_zero m hg), ord_pow' hg m y]; push_cast; ring

theorem ord_prod' {ι : Type*} (s : Finset ι) (h : ι → X.functionField) (hh : ∀ i ∈ s, h i ≠ 0)
    (y : X) : X.ord (∏ i ∈ s, h i) y = ∑ i ∈ s, X.ord (h i) y := by
  induction s using Finset.induction_on with
  | empty => simpa using ord_one y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Scheme.ord_mul (hh a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.2 fun i hi => hh i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hh i (Finset.mem_insert_of_mem hi)]

theorem isCartierAt_of_isRegPt' {x : X} (hx : IsRegPt x) {D : Div X} (hD : D.IsFin) :
    IsCartierAt D x := by
  choose! g hg0 hg1 hg2 using fun y : CodimOne X => (fun hy => exists_uniformizer hx y hy)
  set T : Finset (CodimOne X) :=
    hD.toFinset.filter (fun y => x ∈ closure {y.1}) with hT
  have hmem : ∀ y, y ∈ T ↔ D y ≠ 0 ∧ x ∈ closure {y.1} := by
    intro y
    rw [hT, Finset.mem_filter]
    exact and_congr (Set.Finite.mem_toFinset hD) Iff.rfl
  refine ⟨∏ y ∈ T, g y ^ (D y), Finset.prod_ne_zero_iff.2 fun y hy =>
    zpow_ne_zero _ (hg0 y ((hmem y).1 hy).2), fun y0 hy0 => ?_⟩
  rw [ord_prod' _ _ (fun y hy => zpow_ne_zero _ (hg0 y ((hmem y).1 hy).2))]
  by_cases h0 : y0 ∈ T
  · rw [Finset.sum_eq_single y0]
    · rw [ord_zpow' (hg0 y0 hy0), hg1 y0 hy0]; simp
    · intro y hy hne
      rw [ord_zpow' (hg0 y ((hmem y).1 hy).2), hg2 y ((hmem y).1 hy).2 y0 hy0 (Ne.symm hne)]
      simp
    · exact fun h => absurd h0 h
  · have hD0 : D y0 = 0 := by
      by_contra h; exact h0 ((hmem y0).2 ⟨h, hy0⟩)
    rw [hD0]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : y ≠ y0 := fun h => h0 (h ▸ hy)
    rw [ord_zpow' (hg0 y ((hmem y).1 hy).2), hg2 y ((hmem y).1 hy).2 y0 hy0 (Ne.symm hne)]
    simp

end KLOS.NCP

end
