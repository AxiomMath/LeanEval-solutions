module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge

set_option maxSynthPendingDepth 3

/-!
# Coordinate glue for the universal families (N3.3.a)

The loci `punctured`, `puncturedFst`, `independentLocus` of `Spec κ[x]` and their `κ`-points.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The section `Σ cᵢ bᵢ` of the basis `b` with coordinates `c`. -/
def sectionOfCoords {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E)) (c : Fin n → κ) : L κ E :=
  ∑ i, c i • b i

/-- The `κ`-point `pointOfCoords c` lies in the punctured affine space iff `c ≠ 0`. -/
theorem pointOfCoords_mem_punctured {n : ℕ} (c : Fin n → κ) :
    pointOfCoords c ∈ punctured κ n ↔ c ≠ 0 := by
  change ¬ (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) κ) ⊆
    (pointOfCoords c).asIdeal) ↔ _
  simp only [Set.range_subset_iff, SetLike.mem_coe, mem_pointOfCoords_iff, MvPolynomial.eval_X]
  rw [not_forall, Ne, funext_iff]
  simp [not_forall]


theorem sectionOfCoords_eq_equivFun_symm {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E))
    (c : Fin n → κ) : sectionOfCoords b c = b.equivFun.symm c := by
  simp [sectionOfCoords, Module.Basis.equivFun_symm_apply]

theorem sectionOfCoords_eq_zero_iff {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E))
    (c : Fin n → κ) : sectionOfCoords b c = 0 ↔ c = 0 := by
  rw [sectionOfCoords_eq_equivFun_symm]; exact b.equivFun.symm.map_eq_zero_iff

/-- The open subset of `Spec κ[x₁, …, x₂ₙ]` where the first `n` coordinates are not all zero. -/
def puncturedFst (κ : Type u) [Field κ] (n : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (Set.range fun i : Fin n =>
    (MvPolynomial.X (Fin.castAdd n i) : MvPolynomial (Fin (n + n)) κ)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The coordinates `(c₁, …, c₂ₙ)` give the pair of sections `(Σ_{i<n} cᵢ bᵢ, Σ_{i<n} c_{n+i} bᵢ)`. -/
def pairOfCoords {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E)) (c : Fin (n + n) → κ) :
    L κ E × L κ E :=
  (sectionOfCoords b fun i => c (Fin.castAdd n i), sectionOfCoords b fun i => c (Fin.natAdd n i))


/-- The open subset of `Spec κ[x₁, …, x₂ₙ]` where some `2 × 2` minor of the matrix
`(x₁ … xₙ; x_{n+1} … x_{2n})` is nonzero: the pairs of linearly independent vectors. -/
def independentLocus (κ : Type u) [Field κ] (n : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin (n + n)) κ))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (Set.range fun ij : Fin n × Fin n =>
    (MvPolynomial.X (Fin.castAdd n ij.1) * MvPolynomial.X (Fin.natAdd n ij.2) -
      MvPolynomial.X (Fin.castAdd n ij.2) * MvPolynomial.X (Fin.natAdd n ij.1) :
        MvPolynomial (Fin (n + n)) κ)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- A basis of `L × L` whose coordinates are those of `b` on both factors. -/
theorem exists_pairBasis {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E)) :
    ∃ B : Module.Basis (Fin (n + n)) κ (L κ E × L κ E),
      ∀ v : L κ E × L κ E, pairOfCoords b (fun i => B.repr v i) = v := by
  refine ⟨(b.prod b).reindex finSumFinEquiv, fun v => ?_⟩
  ext
  · simp [pairOfCoords, sectionOfCoords]
  · have h : ∀ i, ((b.prod b).reindex finSumFinEquiv).repr v (Fin.natAdd n i) = b.repr v.2 i := by
      intro i
      rw [Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd]
      simp
    simp only [pairOfCoords, h]
    exact congrArg Subtype.val (b.sum_repr v.2)

theorem pointOfCoords_mem_puncturedFst {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E))
    (c : Fin (n + n) → κ) : pointOfCoords c ∈ puncturedFst κ n ↔ (pairOfCoords b c).1 ≠ 0 := by
  unfold pairOfCoords
  simp only [ne_eq, sectionOfCoords_eq_zero_iff]
  change ¬ (Set.range (fun i : Fin n => (MvPolynomial.X (Fin.castAdd n i) :
    MvPolynomial (Fin (n + n)) κ)) ⊆ (pointOfCoords c).asIdeal) ↔ _
  simp only [Set.range_subset_iff, SetLike.mem_coe, mem_pointOfCoords_iff, MvPolynomial.eval_X]
  rw [funext_iff]
  simp [not_forall]

theorem pair_forall_iff_exists_minor {n : ℕ} (c₁ c₂ : Fin n → κ) :
    (∀ s t : κ, s • c₁ + t • c₂ = 0 → s = 0 ∧ t = 0) ↔
      ∃ i j, c₁ i * c₂ j - c₁ j * c₂ i ≠ 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    by_cases h1 : c₁ = 0
    · exact one_ne_zero (h 1 0 (by simp [h1])).1
    · obtain ⟨i, hi⟩ : ∃ i, c₁ i ≠ 0 := by
        by_contra h'; push Not at h'; exact h1 (funext h')
      have := h (c₂ i) (-c₁ i) (by
        funext j
        have := hne i j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -this)
      exact hi (neg_eq_zero.1 this.2)
  · rintro ⟨i, j, hm⟩ s t hst
    have e1 := congrFun hst i
    have e2 := congrFun hst j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
    constructor
    · have : s * (c₁ i * c₂ j - c₁ j * c₂ i) = 0 := by linear_combination c₂ j * e1 - c₂ i * e2
      exact (mul_eq_zero.1 this).resolve_right hm
    · have : t * (c₁ i * c₂ j - c₁ j * c₂ i) = 0 := by linear_combination c₁ i * e2 - c₁ j * e1
      exact (mul_eq_zero.1 this).resolve_right hm

theorem pointOfCoords_mem_independentLocus {n : ℕ} (b : Module.Basis (Fin n) κ (L κ E))
    (c : Fin (n + n) → κ) :
    pointOfCoords c ∈ independentLocus κ n ↔
      LinearIndependent κ ![(pairOfCoords b c).1, (pairOfCoords b c).2] := by
  unfold pairOfCoords
  simp only [sectionOfCoords_eq_equivFun_symm]
  rw [LinearIndependent.pair_iff]
  have key : ∀ s t : κ, s • b.equivFun.symm (fun i => c (Fin.castAdd n i)) +
      t • b.equivFun.symm (fun i => c (Fin.natAdd n i)) = 0 ↔
        s • (fun i => c (Fin.castAdd n i)) + t • (fun i => c (Fin.natAdd n i)) = 0 := by
    intro s t
    rw [← map_smul, ← map_smul, ← map_add]
    exact b.equivFun.symm.map_eq_zero_iff
  simp only [key]
  rw [pair_forall_iff_exists_minor]
  change ¬ (Set.range (fun ij : Fin n × Fin n =>
    (MvPolynomial.X (Fin.castAdd n ij.1) * MvPolynomial.X (Fin.natAdd n ij.2) -
      MvPolynomial.X (Fin.castAdd n ij.2) * MvPolynomial.X (Fin.natAdd n ij.1) :
        MvPolynomial (Fin (n + n)) κ)) ⊆ (pointOfCoords c).asIdeal) ↔ _
  simp only [Set.range_subset_iff, SetLike.mem_coe, mem_pointOfCoords_iff, map_sub, map_mul,
    MvPolynomial.eval_X]
  simp [not_forall]


end KLOS

end
