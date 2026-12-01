module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember

set_option maxSynthPendingDepth 3

/-!
# Leaves for `badSet_isConstructibleSet` (N6b)

* `exists_family` (**N6b-F**): the universal family `Z(α e₀ + β e₁ + e₂) ⊆ X × 𝔸²_{α,β} → 𝔸²`
  is of finite presentation, and over a `k`-point `v` the number of geometric irreducible
  components of the fibre is `1` iff the member `Z(v₀e₀ + v₁e₁ + e₂)` is irreducible
  (`k = k̄`, so irreducible = geometrically irreducible, and the fibre is the zero scheme of the
  section `v₀e₀ + v₁e₁ + e₂`; `Stacks.LinearSystemScheme.coordSection`).
* `isConstructibleSet_of_isLocallyConstructible` (**N6b-C**): a locally constructible subset of
  `Spec k[a,b]` (noetherian, hence constructible) meets the `k`-points in a constructible set of
  `k²` in the sense of `IsConstructibleSet`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits Topology

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k]

/-- Zariski-constructible subsets of `kⁿ`: finite unions of `{v | P₁(v) = ⋯ = P_m(v) = 0 ≠ Q(v)}`. -/
def IsConstructibleSet {n : ℕ} (B : Set (Fin n → k)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Finset (MvPolynomial (Fin n) k))
    (Q : ι → MvPolynomial (Fin n) k),
    B = ⋃ i, {v | (∀ p ∈ P i, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v (Q i) ≠ 0}

namespace PencilProofs

/-- The `k`-point `v` of `𝔸ⁿ_k = Spec k[x₁..xₙ]`. -/
def pt {n : ℕ} (v : Fin n → k) : Spec (.of (MvPolynomial (Fin n) k)) :=
  (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval v).toRingHom)).base
    (genericPoint (Spec (.of k)))

theorem mem_pt {n : ℕ} (v : Fin n → k) (r : MvPolynomial (Fin n) k) :
    r ∈ (pt v).asIdeal ↔ MvPolynomial.eval v r = 0 := by
  have h : (pt v).asIdeal = Ideal.comap (MvPolynomial.aeval (R := k) v).toRingHom
      (genericPoint (Spec (.of k))).asIdeal := rfl
  have hb : (genericPoint (Spec (.of k)) : PrimeSpectrum k).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime k _ _ (PrimeSpectrum.isPrime _)
  rw [h, Ideal.mem_comap, hb]
  simp

theorem mem_toSet {R : Type u} [CommRing R] (D : PrimeSpectrum.ConstructibleSetData R)
    (x : PrimeSpectrum R) :
    x ∈ D.toSet ↔ ∃ C ∈ D, (∀ a : Fin C.n, C.g a ∈ x.asIdeal) ∧ C.f ∉ x.asIdeal := by
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, PrimeSpectrum.BasicConstructibleSetData.toSet,
    Set.mem_diff, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, exists_prop]

/-- **N6b-C.** -/
theorem isConstructibleSet_of_isLocallyConstructible {n : ℕ}
    (S : Set (Spec (.of (MvPolynomial (Fin n) k)))) (hS : IsLocallyConstructible S) :
    IsConstructibleSet {v : Fin n → k | pt v ∈ S} := by
  classical
  have hc : IsConstructible (S : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) := hS.isConstructible
  obtain ⟨D, hD⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hc
  let e := D.equivFin
  refine ⟨Fin D.card, inferInstance,
    fun i => (Finset.univ.image (e.symm i).1.g), fun i => (e.symm i).1.f, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  have h1 : pt v ∈ S ↔ ∃ C ∈ D, (∀ a : Fin C.n, C.g a ∈ (pt v).asIdeal) ∧ C.f ∉ (pt v).asIdeal := by
    rw [← hD]
    exact mem_toSet D (pt v)
  rw [h1]
  constructor
  · rintro ⟨C, hC, hg, hf⟩
    refine ⟨e ⟨C, hC⟩, ?_⟩
    have hC' : (e.symm (e ⟨C, hC⟩)).1 = C := by rw [e.symm_apply_apply]
    generalize (e.symm (e ⟨C, hC⟩)).1 = C' at hC' ⊢
    subst hC'
    refine ⟨fun p hp => ?_, fun h => hf ((mem_pt v _).2 h)⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_pt v _).1 (hg a)
  · rintro ⟨i, hg, hf⟩
    refine ⟨(e.symm i).1, (e.symm i).2, fun a => (mem_pt v _).2 (hg _ ?_), fun h => hf ((mem_pt v _).1 h)⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩


/-- Restriction of a constructible subset of `k³` to the affine chart `w₂ = 1`. -/
theorem IsConstructibleSet.subst3 {B : Set (Fin 3 → k)} (h : IsConstructibleSet B) :
    IsConstructibleSet {v : Fin 2 → k | ![v 0, v 1, 1] ∈ B} := by
  classical
  obtain ⟨ι, _, P, Q, rfl⟩ := h
  let σ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 1]
  have hσ : ∀ (v : Fin 2 → k) (p : MvPolynomial (Fin 3) k),
      MvPolynomial.eval v (σ p) = MvPolynomial.eval ![v 0, v 1, 1] p := by
    intro v p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      have hX : σ (MvPolynomial.X i) = ![MvPolynomial.X 0, MvPolynomial.X 1, 1] i :=
        MvPolynomial.aeval_X _ _
      rw [map_mul, map_mul, hp, hX]
      fin_cases i <;> simp
  refine ⟨ι, inferInstance, fun i => (P i).image σ, fun i => σ (Q i), ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hσ]

end PencilProofs

end KLOS.Bertini.Jouanolou

end
