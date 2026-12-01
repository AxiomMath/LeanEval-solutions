module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LatticePoisson
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MultidimensionalPoisson

open Complex MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
  (f : SchwartzMap V ℂ)

/-- The positive synthesis phase, dual to Mathlib's negative Fourier analysis convention. -/
noncomputable def phase (a w : V) : ℂ := (𝐞 (⟪a, w⟫) : Circle)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_eq_exp (a w : V) : phase a w =
    Complex.exp (2 * Real.pi * I * (⟪w, a⟫ : ℝ)) := by
  rw [phase, Real.fourierChar_apply, real_inner_comm]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_phase (a w : V) : ‖phase a w‖ = 1 := Circle.norm_coe _

/-- Absolute summability of the actual Fourier transform on the dual lattice. -/
theorem summable_dual_fourier :
    Summable (fun w : LatticePoisson.dualLattice L => 𝓕 (f : V → ℂ) (w : V)) := by
  have h := LatticePoisson.summable_periodisation (LatticePoisson.dualLattice L)
    (SchwartzMap.fourierTransformCLM ℂ f) 0
  simpa only [zero_add, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] using h

theorem summable_dual_phase (a : V) :
    Summable (fun w : LatticePoisson.dualLattice L =>
      𝓕 (f : V → ℂ) (w : V) * phase a (w : V)) := by
  apply Summable.of_norm
  convert (summable_dual_fourier L f).norm using 1
  funext w
  rw [norm_mul, norm_phase, mul_one]

/-- Affine full-rank lattice Poisson summation, in multiplication notation. -/
theorem affine_poisson (a : V) :
    (∑' n : L, (f : V → ℂ) (a + n)) = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' w : LatticePoisson.dualLattice L, 𝓕 (f : V → ℂ) (w : V) * phase a (w : V) := by
  rw [← LatticePoisson.periodisation_apply, LatticePoisson.periodisation_eq_tsum_fourier,
    ← tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [phase, Circle.smul_def, smul_eq_mul]
  ring

/-- Actual absolute summability survives any finite family of offsets and coefficients. -/
theorem summable_finite_dual {ι : Type*} [Fintype ι] (A : ι → ℂ) (a : ι → V) :
    Summable (fun w : LatticePoisson.dualLattice L =>
      𝓕 (f : V → ℂ) (w : V) * ∑ i, A i * phase (a i) (w : V)) := by
  have h := summable_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    (summable_dual_phase L f (a i)).mul_left (A i))
  refine h.congr (fun w => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Finite-offset full-rank Poisson; the finite Fourier factor uses the actual synthesis phase. -/
theorem finite_offset_poisson {ι : Type*} [Fintype ι] (A : ι → ℂ) (a : ι → V) :
    (∑ i, A i * ∑' n : L, (f : V → ℂ) (a i + n)) =
      (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : LatticePoisson.dualLattice L,
        𝓕 (f : V → ℂ) (w : V) * ∑ i, A i * phase (a i) (w : V) := by
  classical
  simp_rw [affine_poisson L f]
  calc
    _ = (ZLattice.covolume L : ℂ)⁻¹ * ∑ i, ∑' w : LatticePoisson.dualLattice L,
        A i * (𝓕 (f : V → ℂ) (w : V) * phase (a i) (w : V)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [tsum_mul_left]
      ring
    _ = (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : LatticePoisson.dualLattice L,
        ∑ i, A i * (𝓕 (f : V → ℂ) (w : V) * phase (a i) (w : V)) := by
      congr 1
      exact (Summable.tsum_finsetSum (fun i _ => (summable_dual_phase L f (a i)).mul_left (A i))).symm
    _ = _ := by
      congr 1
      apply tsum_congr
      intro w
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end General

section ScaledIntegerLattice

/-- Integer coordinate vectors with real spacing c in the canonical Euclidean space. -/
noncomputable def latticePoint (d : ℕ) (c : ℝ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => c * (n i : ℝ))

@[simp] theorem latticePoint_apply (d : ℕ) (c : ℝ) (n : Fin d → ℤ) (i : Fin d) :
    latticePoint d c n i = c * (n i : ℝ) := rfl

noncomputable def scaledBasis (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.unitsSMul (fun _ => Units.mk0 c hc)

noncomputable def scaledLattice (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range (scaledBasis d c hc))

instance scaledLattice_discrete (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    DiscreteTopology (scaledLattice d c hc) := by unfold scaledLattice; infer_instance

instance scaledLattice_full (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    IsZLattice ℝ (scaledLattice d c hc) := by unfold scaledLattice; infer_instance

noncomputable def scaledIntBasis (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    Basis (Fin d) ℤ (scaledLattice d c hc) := (scaledBasis d c hc).restrictScalars ℤ

@[simp] theorem scaledBasis_apply (d : ℕ) (c : ℝ) (hc : c ≠ 0) (i : Fin d) :
    scaledBasis d c hc i = c • EuclideanSpace.basisFun (Fin d) ℝ i := by
  simp [scaledBasis, Basis.unitsSMul_apply, Units.smul_def]

@[simp] theorem scaledIntBasis_coe (d : ℕ) (c : ℝ) (hc : c ≠ 0) (i : Fin d) :
    ((scaledIntBasis d c hc i : scaledLattice d c hc) : EuclideanSpace ℝ (Fin d)) =
      scaledBasis d c hc i := Basis.restrictScalars_apply _ _ _

/-- The real basis induced from the integer lattice basis is exactly the scaled orthonormal basis. -/
theorem scaledIntBasis_real (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (scaledIntBasis d c hc).ofZLatticeBasis ℝ (scaledLattice d c hc) = scaledBasis d c hc := by
  ext i
  rw [Basis.ofZLatticeBasis_apply, scaledIntBasis_coe]

/-- The canonical fundamental parallelotope of an orthonormal basis has volume one. -/
theorem std_fundamental_volume (d : ℕ) :
    volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = 1 := by
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  change (volume (parallelepiped (EuclideanSpace.basisFun (Fin d) ℝ))).toReal = 1
  rw [OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]

/-- The covolume of c times the integer lattice is c^d for positive c. -/
theorem scaledLattice_covolume (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ZLattice.covolume (scaledLattice d c hc.ne') = c ^ d := by
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (scaledIntBasis d c hc.ne')
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, std_fundamental_volume, mul_one]
  have he : ((↑) ∘ scaledIntBasis d c hc.ne') = scaledBasis d c hc.ne' := by
    funext i
    exact scaledIntBasis_coe d c hc.ne' i
  rw [he, scaledBasis, Basis.det_unitsSMul_self]
  simp [abs_of_pos hc]

noncomputable def integerLatticeEquiv (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (Fin d → ℤ) ≃ scaledLattice d c hc := (scaledIntBasis d c hc).equivFun.toEquiv.symm

/-- Integer coordinates enumerate the actual scaled lattice without multiplicity. -/
theorem integerLatticeEquiv_coe (d : ℕ) (c : ℝ) (hc : c ≠ 0) (n : Fin d → ℤ) :
    ((integerLatticeEquiv d c hc n : scaledLattice d c hc) : EuclideanSpace ℝ (Fin d)) =
      latticePoint d c n := by
  change (((scaledIntBasis d c hc).equivFun.symm n : scaledLattice d c hc) :
    EuclideanSpace ℝ (Fin d)) = latticePoint d c n
  rw [Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum]
  ext j
  simp [SetLike.val_smul, scaledIntBasis_coe, scaledBasis_apply, EuclideanSpace.basisFun_apply,
    Pi.single_apply, latticePoint, mul_comm]

/-- Each dual basis vector is the corresponding standard vector divided by c. -/
theorem scaled_dualBasis (d : ℕ) (c : ℝ) (hc : c ≠ 0) (i : Fin d) :
    LatticePoisson.dualBasisR (scaledLattice d c hc) (scaledIntBasis d c hc) i =
      c⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j
  have h := LatticePoisson.inner_dualBasisR (scaledLattice d c hc) (scaledIntBasis d c hc)
    (EuclideanSpace.basisFun (Fin d) ℝ j) i
  rw [EuclideanSpace.basisFun_inner, LatticePoisson.latticeEquivFun_apply, scaledIntBasis_real,
    scaledBasis, Basis.repr_unitsSMul] at h
  simpa [Units.smul_def, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm] using h

noncomputable def dualIntegerEquiv (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (Fin d → ℤ) ≃ LatticePoisson.dualLattice (scaledLattice d c hc) :=
  (LatticePoisson.dualLatticeEquiv (scaledLattice d c hc) (scaledIntBasis d c hc)).symm

/-- Dual integer coordinates have the actual Fourier frequency m/c. -/
theorem dualIntegerEquiv_coe (d : ℕ) (c : ℝ) (hc : c ≠ 0) (m : Fin d → ℤ) :
    ((dualIntegerEquiv d c hc m : LatticePoisson.dualLattice (scaledLattice d c hc)) :
      EuclideanSpace ℝ (Fin d)) = latticePoint d c⁻¹ m := by
  rw [LatticePoisson.dualLatticeEquiv_symm_repr (scaledLattice d c hc) (scaledIntBasis d c hc)]
  have he : LatticePoisson.dualLatticeEquiv (scaledLattice d c hc) (scaledIntBasis d c hc)
      (dualIntegerEquiv d c hc m) = m := Equiv.apply_symm_apply _ _
  rw [he]
  ext j
  simp [scaled_dualBasis, EuclideanSpace.basisFun_apply, Pi.single_apply, latticePoint,
    smul_smul, mul_comm]

/-- Genuine absolute summability on every positive scaled integer lattice. -/
theorem summable_scaled (d : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin d)) :
    Summable (fun n : Fin d → ℤ => f (a + latticePoint d c n)) := by
  have h := (integerLatticeEquiv d c hc.ne').summable_iff.mpr
    (LatticePoisson.summable_periodisation (scaledLattice d c hc.ne') f a)
  change Summable (fun n : Fin d → ℤ => f (a +
    ((integerLatticeEquiv d c hc.ne' n : scaledLattice d c hc.ne') : EuclideanSpace ℝ (Fin d)))) at h
  simpa only [integerLatticeEquiv_coe] using h

/-- The scaled affine formula has covolume c^d and dual frequency m/c. -/
theorem scaled_affine_poisson (d : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin d)) :
    (∑' n : Fin d → ℤ, f (a + latticePoint d c n)) = ((c ^ d : ℝ) : ℂ)⁻¹ *
      ∑' m : Fin d → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d c⁻¹ m) *
        phase a (latticePoint d c⁻¹ m) := by
  have h := affine_poisson (scaledLattice d c hc.ne') f a
  rw [scaledLattice_covolume d hc] at h
  rw [← (integerLatticeEquiv d c hc.ne').tsum_eq
    (fun n : scaledLattice d c hc.ne' => f (a + (n : EuclideanSpace ℝ (Fin d)))),
    ← (dualIntegerEquiv d c hc.ne').tsum_eq
      (fun w : LatticePoisson.dualLattice (scaledLattice d c hc.ne') =>
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (w : EuclideanSpace ℝ (Fin d)) *
          phase a (w : EuclideanSpace ℝ (Fin d)))] at h
  simpa only [integerLatticeEquiv_coe, dualIntegerEquiv_coe] using h

/-- Concrete finite-offset multidimensional Poisson with any positive real spacing. -/
theorem scaled_finite_poisson {ι : Type*} [Fintype ι] (d : ℕ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {c : ℝ} (hc : 0 < c)
    (A : ι → ℂ) (a : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i, A i * ∑' n : Fin d → ℤ, f (a i + latticePoint d c n)) = ((c ^ d : ℝ) : ℂ)⁻¹ *
      ∑' m : Fin d → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d c⁻¹ m) *
        ∑ i, A i * phase (a i) (latticePoint d c⁻¹ m) := by
  have h := finite_offset_poisson (scaledLattice d c hc.ne') f A a
  rw [scaledLattice_covolume d hc,
    ← (dualIntegerEquiv d c hc.ne').tsum_eq
      (fun w : LatticePoisson.dualLattice (scaledLattice d c hc.ne') =>
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (w : EuclideanSpace ℝ (Fin d)) *
          ∑ i, A i * phase (a i) (w : EuclideanSpace ℝ (Fin d)))] at h
  simp only [dualIntegerEquiv_coe] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have he := (integerLatticeEquiv d c hc.ne').tsum_eq
    (fun n : scaledLattice d c hc.ne' => f (a i + (n : EuclideanSpace ℝ (Fin d))))
  simpa only [integerLatticeEquiv_coe] using he

/-- Absolute summability of the complete finite Fourier factor at scaled frequencies. -/
theorem summable_scaled_finite_dual {ι : Type*} [Fintype ι] (d : ℕ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {c : ℝ} (hc : 0 < c)
    (A : ι → ℂ) (a : ι → EuclideanSpace ℝ (Fin d)) :
    Summable (fun m : Fin d → ℤ => 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (latticePoint d c⁻¹ m) * ∑ i, A i * phase (a i) (latticePoint d c⁻¹ m)) := by
  have h := (dualIntegerEquiv d c hc.ne').summable_iff.mpr
    (summable_finite_dual (scaledLattice d c hc.ne') f A a)
  change Summable (fun m : Fin d → ℤ =>
    𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) ((dualIntegerEquiv d c hc.ne' m :
      LatticePoisson.dualLattice (scaledLattice d c hc.ne')) : EuclideanSpace ℝ (Fin d)) *
    ∑ i, A i * phase (a i) ((dualIntegerEquiv d c hc.ne' m :
      LatticePoisson.dualLattice (scaledLattice d c hc.ne')) : EuclideanSpace ℝ (Fin d))) at h
  simpa only [dualIntegerEquiv_coe] using h

/-- Coordinatewise division-with-remainder, with all negative integer vectors included. -/
noncomputable def residueEquiv (d q : ℕ) [NeZero q] :
    (Fin d → ℤ) ≃ ((Fin d → Fin q) × (Fin d → ℤ)) :=
  (Equiv.piCongrRight (fun _ : Fin d =>
    (Int.divModEquiv q).trans (Equiv.prodComm ℤ (Fin q)))).trans
      (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fin q) (fun _ => ℤ))

@[simp] theorem residueEquiv_symm_apply (d q : ℕ) [NeZero q]
    (a : Fin d → Fin q) (n : Fin d → ℤ) (i : Fin d) :
    (residueEquiv d q).symm (a,n) i = n i * q + (a i).val := rfl

noncomputable def residues (d q : ℕ) [NeZero q] (n : Fin d → ℤ) : Fin d → Fin q :=
  (residueEquiv d q n).1

noncomputable def residuePoint (d q : ℕ) (a : Fin d → Fin q) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ((a i).val : ℝ))

@[simp] theorem residuePoint_apply (d q : ℕ) (a : Fin d → Fin q) (i : Fin d) :
    residuePoint d q a i = (a i).val := rfl

theorem residue_point_decomposition (d q : ℕ) [NeZero q]
    (a : Fin d → Fin q) (n : Fin d → ℤ) :
    latticePoint d 1 ((residueEquiv d q).symm (a,n)) =
      residuePoint d q a + latticePoint d (q : ℝ) n := by
  ext i
  simp [latticePoint, residuePoint, residueEquiv_symm_apply]
  ring

/-- Every finite-residue periodic weight is bounded, hence its Schwartz lattice series converges absolutely. -/
theorem summable_periodic (d q : ℕ) [NeZero q]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → Fin q) → ℂ) :
    Summable (fun n : Fin d → ℤ => A (residues d q n) * f (latticePoint d 1 n)) := by
  classical
  have hs := summable_scaled d f (by norm_num : (0 : ℝ) < 1) 0
  simp only [zero_add] at hs
  let C : ℝ := ∑ a : Fin d → Fin q, ‖A a‖
  have hA (a : Fin d → Fin q) : ‖A a‖ ≤ C :=
    Finset.single_le_sum (fun b _ => norm_nonneg (A b)) (Finset.mem_univ a)
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)) (hs.norm.mul_left C)

/-- The weighted integer-vector sum is exactly its finite residue decomposition. -/
theorem periodic_eq_residue_sum (d q : ℕ) [NeZero q]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → Fin q) → ℂ) :
    (∑' n : Fin d → ℤ, A (residues d q n) * f (latticePoint d 1 n)) =
      ∑ a : Fin d → Fin q, A a * ∑' n : Fin d → ℤ,
        f (residuePoint d q a + latticePoint d (q : ℝ) n) := by
  classical
  let F : (Fin d → ℤ) → ℂ := fun n => A (residues d q n) * f (latticePoint d 1 n)
  have hs : Summable (fun p : (Fin d → Fin q) × (Fin d → ℤ) => F ((residueEquiv d q).symm p)) :=
    (residueEquiv d q).symm.summable_iff.mpr (summable_periodic d q f A)
  change (∑' n, F n) = _
  rw [← (residueEquiv d q).symm.tsum_eq F, hs.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp [F, residues]
  rw [Equiv.apply_symm_apply, residue_point_decomposition]

/-- Actual multidimensional Poisson for a finite-residue periodic weight; d=3 is the three-variable formula. -/
theorem periodic_poisson (d q : ℕ) [NeZero q]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → Fin q) → ℂ) :
    (∑' n : Fin d → ℤ, A (residues d q n) * f (latticePoint d 1 n)) =
      (((q : ℝ) ^ d : ℝ) : ℂ)⁻¹ * ∑' m : Fin d → ℤ,
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (q : ℝ)⁻¹ m) *
          ∑ a : Fin d → Fin q, A a * phase (residuePoint d q a) (latticePoint d (q : ℝ)⁻¹ m) := by
  rw [periodic_eq_residue_sum]
  exact scaled_finite_poisson d f (by exact_mod_cast NeZero.pos q) A (residuePoint d q)

/-- The finite residue phase is the literal positive multidimensional additive exponential. -/
theorem residue_phase_eq_exp (d q : ℕ) (a : Fin d → Fin q) (m : Fin d → ℤ) :
    phase (residuePoint d q a) (latticePoint d (q : ℝ)⁻¹ m) =
      Complex.exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * ((a i).val : ℝ)) / (q : ℝ))) := by
  rw [phase_eq_exp]
  congr 2
  rw [← Complex.ofReal_div]
  congr 1
  rw [PiLp.inner_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [latticePoint_apply, residuePoint_apply, Real.inner_apply]
  ring

/-- Fully explicit finite-residue Poisson with frequency vector m/q and covolume q^d. -/
theorem periodic_poisson_exp (d q : ℕ) [NeZero q]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → Fin q) → ℂ) :
    (∑' n : Fin d → ℤ, A (residues d q n) * f (latticePoint d 1 n)) =
      (((q : ℝ) ^ d : ℝ) : ℂ)⁻¹ * ∑' m : Fin d → ℤ,
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (q : ℝ)⁻¹ m) *
          ∑ a : Fin d → Fin q, A a *
            Complex.exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * ((a i).val : ℝ)) / (q : ℝ))) := by
  simpa only [residue_phase_eq_exp] using periodic_poisson d q f A

end ScaledIntegerLattice

end DirichletWeylBound.MultidimensionalPoisson
