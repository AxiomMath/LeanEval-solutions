module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.InvariantLine
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenPointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-d (V3b): the point count of `U`

`#U(𝔽_{p^n}) = Σ_{y, deg y ∣ n} deg y = p^n + O(p^{n/2})`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)

section OpenLine

variable (e : U ⟶ Spec (.of (Polynomial (ZMod p)))) [IsOpenImmersion e]
  (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p)))) = f)

/-- The complement of a nonempty open of `𝔸¹` lies in the zero locus of a nonzero polynomial. -/
theorem exists_ne_zero_mem_of_not_mem_range [Nonempty U] :
    ∃ g : Polynomial (ZMod p), g ≠ 0 ∧
      ∀ P : PrimeSpectrum (Polynomial (ZMod p)), P ∉ Set.range e.base → g ∈ P.asIdeal := by
  set C : Set (PrimeSpectrum (Polynomial (ZMod p))) := (Set.range e.base)ᶜ with hC
  have hCc : IsClosed C := e.isOpenEmbedding.isOpen_range.isClosed_compl
  have h0 : (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial (ZMod p))) ∉ C := by
    obtain ⟨v⟩ := ‹Nonempty U›
    intro hC0
    refine hC0 ?_
    have hsp : (⟨⊥, inferInstance⟩ : PrimeSpectrum (Polynomial (ZMod p))) ⤳ e.base v :=
      PrimeSpectrum.le_iff_specializes _ _ |>.1 bot_le
    exact hsp.mem_open e.isOpenEmbedding.isOpen_range ⟨v, rfl⟩
  have hI : PrimeSpectrum.vanishingIdeal C ≠ ⊥ := by
    intro hbot
    apply h0
    have : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal C : Set _) = C := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hCc.closure_eq]
    rw [← this, hbot]
    simp
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨g, hg0, fun P hP => ?_⟩
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 hg P hP

/-- The `X`-coordinate of a `K`-point of an open of `𝔸¹`. -/
def pointCoord (e : U ⟶ Spec (.of (Polynomial (ZMod p)))) (K : Type) [Field K] [Algebra (ZMod p)
    K] (u : fieldValuedPoints f K) : K :=
  (Spec.preimage (u.1 ≫ e)).hom Polynomial.X

include he in
theorem pointCoord_injective (K : Type) [Field K] [Algebra (ZMod p) K] :
    Function.Injective (pointCoord f e K) := by
  intro u v huv
  have hinjV : Function.Injective fun u : fieldValuedPoints f K =>
      (⟨u.1 ≫ e, by rw [Category.assoc, he]; exact u.2⟩ : fieldValuedPoints
        (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))) K) :=
    fun u u' h => Subtype.ext ((cancel_mono e).1 (congrArg Subtype.val h))
  exact hinjV (injective_fieldValuedPoints_affineLine (k := ZMod p) K huv)

include he in
theorem exists_pointCoord_eq (K : Type) [Field K] [Algebra (ZMod p) K] (g : Polynomial (ZMod p))
    (hg : ∀ P : PrimeSpectrum (Polynomial (ZMod p)), P ∉ Set.range e.base → g ∈ P.asIdeal)
    (a : K) (ha : Polynomial.aeval a g ≠ 0) : ∃ u, pointCoord f e K u = a := by
  let φ : CommRingCat.of (Polynomial (ZMod p)) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (Polynomial.aeval a : Polynomial (ZMod p) →ₐ[ZMod p] K).toRingHom
  let s : Spec (.of K) ⟶ Spec (.of (Polynomial (ZMod p))) := Spec.map φ
  have hrange : Set.range s.base ⊆ Set.range e.base := by
    rintro _ ⟨t, rfl⟩
    by_contra hnot
    have := hg _ hnot
    have h2 : t.asIdeal = ⊥ := @Ideal.eq_bot_of_prime K _ t.asIdeal t.isPrime
    change g ∈ Ideal.comap (Polynomial.aeval a : Polynomial (ZMod p) →ₐ[ZMod p] K).toRingHom
      t.asIdeal at this
    rw [h2, Ideal.mem_comap, Ideal.mem_bot] at this
    exact ha this
  have hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p)))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) K)) := by
    rw [← Spec.map_comp]
    congr 1
    ext c
    simp [φ]
  refine ⟨⟨IsOpenImmersion.lift e s hrange, ?_⟩, ?_⟩
  · rw [← he, ← Category.assoc, IsOpenImmersion.lift_fac]; exact hs
  · unfold pointCoord
    simp only [IsOpenImmersion.lift_fac, s]
    rw [Spec.preimage_map]
    simp [φ]

include he in
theorem card_fieldValuedPoints_le (K : Type) [Field K] [Algebra (ZMod p) K] [Finite K] :
    Nat.card (fieldValuedPoints f K) ≤ Nat.card K :=
  Nat.card_le_card_of_injective _ (pointCoord_injective f e he K)

include he in
theorem card_sub_natDegree_le_card_fieldValuedPoints (K : Type) [Field K] [Algebra (ZMod p) K]
    [Finite K] (g : Polynomial (ZMod p)) (hg0 : g ≠ 0)
    (hg : ∀ P : PrimeSpectrum (Polynomial (ZMod p)), P ∉ Set.range e.base → g ∈ P.asIdeal) :
    Nat.card K ≤ Nat.card (fieldValuedPoints f K) + g.natDegree := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hfin : Finite (fieldValuedPoints f K) :=
    Finite.of_injective _ (pointCoord_injective f e he K)
  have : Fintype (fieldValuedPoints f K) := Fintype.ofFinite _
  have hinj := pointCoord_injective f e he K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : (Finset.univ.filter fun a : K => Polynomial.aeval a g ≠ 0).card ≤
      Fintype.card (fieldValuedPoints f K) := by
    refine (Finset.card_le_card (t := Finset.univ.image (pointCoord f e K)) ?_).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    intro a ha
    obtain ⟨u, hu⟩ := exists_pointCoord_eq f e he K g hg a (by simpa using ha)
    exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
  have h2 : (Finset.univ.filter fun a : K => ¬ Polynomial.aeval a g ≠ 0).card ≤ g.natDegree := by
    have hm : g.map (algebraMap (ZMod p) K) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective]
    calc _ ≤ (g.map (algebraMap (ZMod p) K)).roots.toFinset.card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hm, Polynomial.IsRoot,
            Polynomial.eval_map, ← Polynomial.aeval_def]
          exact ha
      _ ≤ Multiset.card (g.map (algebraMap (ZMod p) K)).roots := Multiset.toFinset_card_le _
      _ ≤ _ := by
          refine (Polynomial.card_roots' _).trans ?_
          rw [Polynomial.natDegree_map]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
    (fun a => Polynomial.aeval a g ≠ 0)
  rw [Finset.card_univ] at this
  omega

/-- `frobSum` of the constant function `1` is the number of `K`-points, `[K : 𝔽_p] = n`. -/
theorem frobSum_one_eq_natCard [QuasiCompact f] (K : Type) [Field K] [Algebra (ZMod p) K]
    [Finite K] {n : ℕ} (hn : 0 < n) (hK : Module.finrank (ZMod p) K = n) :
    frobSum f x (fun _ => (1 : ℝ)) n = (Nat.card (fieldValuedPoints f K) : ℝ) := by
  classical
  have hS : {y : closedPoints U | residueDegree f y.1 ∣ n}.Finite :=
    (finite_setOf_closedPoints_residueDegree_le f n).subset fun y hy => Nat.le_of_dvd hn hy
  unfold frobSum
  simp only [mul_one]
  show ∑ᶠ y ∈ {y : closedPoints U | residueDegree f y.1 ∣ n}, (residueDegree f y.1 : ℝ) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  have hset : hS.toFinset = (closedPointsDegreeLE f (Module.finrank (ZMod p) K)).filter
      (fun x => residueDegree f x.1 ∣ Module.finrank (ZMod p) K) := by
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, closedPointsDegreeLE,
      hK]
    exact ⟨fun h => ⟨Nat.le_of_dvd hn h, h⟩, fun h => h.2⟩
  rw [hset, natCard_fieldValuedPoints f K, Nat.cast_sum]

include he in
/-- **(NS-d)** Point count of an open of the affine line (the case needed: `T' ∖ Z`).

`#U(𝔽_{p^n}) = p^n − #(𝔸¹ ∖ U)(𝔽_{p^n})`, and the complement is cut out by a nonzero polynomial,
so it has `O(1)` points.  In fact `|frobSum f x 1 n − p^n| ≤ deg g` for a fixed `g ≠ 0`. -/
theorem pointCount_asymptotic [QuasiCompact f] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |frobSum f x (fun _ => (1 : ℝ)) n - (p : ℝ) ^ n| ≤ C * Real.sqrt p ^ n := by
  obtain ⟨g, hg0, hg⟩ := exists_ne_zero_mem_of_not_mem_range e
  refine ⟨g.natDegree, fun n hn => ?_⟩
  obtain ⟨K, _, _, hKfin, hrank⟩ := exists_finite_extension_finrank_eq (k := ZMod p) p n hn
  have hcard : Nat.card K = p ^ n := by
    have : Module.Finite (ZMod p) K := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K), hrank, Nat.card_zmod]
  rw [frobSum_one_eq_natCard f x K hn hrank]
  have h1 := card_fieldValuedPoints_le f e he K
  have h2 := card_sub_natDegree_le_card_fieldValuedPoints f e he K g hg0 hg
  rw [hcard] at h1 h2
  have h1' : (Nat.card (fieldValuedPoints f K) : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast h1
  have h2' : (p : ℝ) ^ n ≤ Nat.card (fieldValuedPoints f K) + g.natDegree := by exact_mod_cast h2
  have hs : (1 : ℝ) ≤ Real.sqrt p ^ n := by
    apply one_le_pow₀
    rw [Real.one_le_sqrt]
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [abs_le]
  constructor
  · nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ g.natDegree)]
  · nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ g.natDegree), (Nat.cast_nonneg (Nat.card
      (fieldValuedPoints f K)) : (0:ℝ) ≤ _)]

end OpenLine

end DirichletWeylBound.CharSum.NoStableLine
