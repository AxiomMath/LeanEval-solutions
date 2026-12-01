module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCyclicCovers
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-!
# The sister bundle as a free-by-cyclic group

This file realizes the integral matrix from `SisterBundleCyclicCovers` by an
explicit automorphism of the free group on two generators.
-/

namespace Submission.SisterBundleMappingTorus

open SisterBundleCyclicCovers

noncomputable section

abbrev FibreGroup := FreeGroup (Fin 2)

def fibreGeneratorA : FibreGroup := FreeGroup.of 0

def fibreGeneratorB : FibreGroup := FreeGroup.of 1

/-- The free-group automorphism on generators, before packaging it as an
equivalence: `a ↦ a⁻³b⁻¹`, `b ↦ a`. -/
def sisterMonodromyHom : FibreGroup →* FibreGroup :=
  FreeGroup.lift ![fibreGeneratorA ^ (-3 : ℤ) * fibreGeneratorB⁻¹,
    fibreGeneratorA]

/-- The inverse substitution: `a ↦ b`, `b ↦ a⁻¹b⁻³`. -/
def sisterMonodromyInverseHom : FibreGroup →* FibreGroup :=
  FreeGroup.lift ![fibreGeneratorB,
    fibreGeneratorA⁻¹ * fibreGeneratorB ^ (-3 : ℤ)]

theorem sisterMonodromyInverseHom_comp_sisterMonodromyHom :
    sisterMonodromyInverseHom.comp sisterMonodromyHom =
      MonoidHom.id FibreGroup := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    simp [sisterMonodromyHom, sisterMonodromyInverseHom,
      fibreGeneratorA, fibreGeneratorB]

theorem sisterMonodromyHom_comp_sisterMonodromyInverseHom :
    sisterMonodromyHom.comp sisterMonodromyInverseHom =
      MonoidHom.id FibreGroup := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    simp [sisterMonodromyHom, sisterMonodromyInverseHom,
      fibreGeneratorA, fibreGeneratorB]

/-- The monodromy automorphism of the rank-two free fibre group. -/
def sisterMonodromyAut : MulAut FibreGroup where
  toFun := sisterMonodromyHom
  invFun := sisterMonodromyInverseHom
  left_inv x := by
    have h := DFunLike.congr_fun
      sisterMonodromyInverseHom_comp_sisterMonodromyHom x
    exact h
  right_inv x := by
    have h := DFunLike.congr_fun
      sisterMonodromyHom_comp_sisterMonodromyInverseHom x
    exact h
  map_mul' x y := sisterMonodromyHom.map_mul x y

/-- Exponent sums of the two free generators. -/
def fibreExponent : FibreGroup →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (Pi.single i 1))

/-- On exponent sums, the explicit free-group automorphism is exactly the
matrix `sisterMonodromy`. -/
theorem fibreExponent_sisterMonodromyHom :
    fibreExponent.comp sisterMonodromyHom =
      (AddMonoidHom.toMultiplicative
        (Matrix.toLin' sisterMonodromy).toAddMonoidHom).comp
        fibreExponent := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    apply Multiplicative.toAdd.injective <;>
    funext j <;>
    fin_cases j <;>
    norm_num [fibreExponent, sisterMonodromyHom, fibreGeneratorA,
      fibreGeneratorB, sisterMonodromy, Matrix.mulVec, Fin.sum_univ_two,
      Pi.single_apply]

theorem fibreExponent_sisterMonodromyAut_apply (x : FibreGroup) :
    (fibreExponent (sisterMonodromyAut x)).toAdd =
      Matrix.toLin' sisterMonodromy (fibreExponent x).toAdd := by
  have h := DFunLike.congr_fun fibreExponent_sisterMonodromyHom x
  exact congrArg Multiplicative.toAdd h

theorem fibreExponent_sisterMonodromyAut_pow_apply
    (d : ℕ) (x : FibreGroup) :
    (fibreExponent ((sisterMonodromyAut ^ d) x)).toAdd =
      Matrix.toLin' (sisterMonodromy ^ d) (fibreExponent x).toAdd := by
  induction d generalizing x with
  | zero => simp [Matrix.toLin'_one]
  | succ d ih =>
      rw [pow_succ, pow_succ, Matrix.toLin'_mul_apply]
      change (fibreExponent
        ((sisterMonodromyAut ^ d) (sisterMonodromyAut x))).toAdd = _
      rw [ih, fibreExponent_sisterMonodromyAut_apply]

/-- The quotient of the fibre free group obtained by taking exponent sums
and then imposing the image of `φᵈ - I`. -/
def fibreTorsionQuotientHom (d : ℕ) :
    FibreGroup →* TorsionQuotient d :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd
    (Submodule.Quotient.mk (Pi.single i 1)))

theorem fibreTorsionQuotientHom_apply (d : ℕ) (x : FibreGroup) :
    (fibreTorsionQuotientHom d x).toAdd =
      Submodule.Quotient.mk (fibreExponent x).toAdd := by
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · simp [fibreTorsionQuotientHom, fibreExponent]
  · intro i
    simp [fibreTorsionQuotientHom, fibreExponent]
  · intro i hi
    simp [fibreTorsionQuotientHom, fibreExponent]
  · intro a b ha hb
    rw [(fibreTorsionQuotientHom d).map_mul,
      fibreExponent.map_mul]
    change (fibreTorsionQuotientHom d a).toAdd +
        (fibreTorsionQuotientHom d b).toAdd =
      Submodule.Quotient.mk
        ((fibreExponent a).toAdd + (fibreExponent b).toAdd)
    rw [Submodule.Quotient.mk_add, ha, hb]

def fibreWord (v : Fin 2 → ℤ) : FibreGroup :=
  fibreGeneratorA ^ (v 0) * fibreGeneratorB ^ (v 1)

theorem fibreExponent_fibreWord (v : Fin 2 → ℤ) :
    (fibreExponent (fibreWord v)).toAdd = v := by
  funext i
  fin_cases i <;>
    simp [fibreWord, fibreExponent, fibreGeneratorA, fibreGeneratorB,
      ]

theorem fibreTorsionQuotientHom_fibreWord (d : ℕ) (v : Fin 2 → ℤ) :
    (fibreTorsionQuotientHom d (fibreWord v)).toAdd =
      Submodule.Quotient.mk v := by
  rw [fibreTorsionQuotientHom_apply, fibreExponent_fibreWord]

theorem fibreTorsionQuotientHom_exists_preimage
    (d : ℕ) (y : TorsionLattice d) :
    ∃ x, (fibreTorsionQuotientHom d x).toAdd = y := by
  refine Quotient.inductionOn' y ?_
  intro v
  exact ⟨fibreWord v, fibreTorsionQuotientHom_fibreWord d v⟩

theorem fibreTorsionQuotientHom_surjective (d : ℕ) :
    Function.Surjective (fibreTorsionQuotientHom d) := by
  intro y
  obtain ⟨x, hx⟩ := fibreTorsionQuotientHom_exists_preimage d y.toAdd
  refine ⟨x, ?_⟩
  exact Multiplicative.toAdd.injective hx

theorem monodromy_sub_mem_range (d : ℕ) (v : Fin 2 → ℤ) :
    Matrix.toLin' (sisterMonodromy ^ d) v - v ∈
      (Matrix.toLin' (sisterMonodromy ^ d - 1)).range := by
  refine ⟨v, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]

theorem monodromy_mkQ_eq_mkQ (d : ℕ) (v : Fin 2 → ℤ) :
    (Matrix.toLin' (sisterMonodromy ^ d - 1)).range.mkQ
        (Matrix.toLin' (sisterMonodromy ^ d) v) =
      (Matrix.toLin' (sisterMonodromy ^ d - 1)).range.mkQ v := by
  rw [← sub_eq_zero, ← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  exact monodromy_sub_mem_range d v

theorem fibreTorsionQuotientHom_sisterMonodromyAut_pow
    (d : ℕ) :
    (fibreTorsionQuotientHom d).comp
        (sisterMonodromyAut ^ d).toMonoidHom =
      fibreTorsionQuotientHom d := by
  apply FreeGroup.ext_hom
  intro x
  apply Multiplicative.toAdd.injective
  change (fibreTorsionQuotientHom d
      ((sisterMonodromyAut ^ d) (FreeGroup.of x))).toAdd =
    (fibreTorsionQuotientHom d (FreeGroup.of x)).toAdd
  rw [fibreTorsionQuotientHom_apply,
    fibreTorsionQuotientHom_apply,
    fibreExponent_sisterMonodromyAut_pow_apply]
  simpa only [Submodule.mkQ_apply] using
    monodromy_mkQ_eq_mkQ d (fibreExponent (FreeGroup.of x)).toAdd

theorem fibreTorsionQuotientHom_sisterMonodromyAut_zpow_apply
    (d : ℕ) (n : ℤ) (x : FibreGroup) :
    fibreTorsionQuotientHom d
        (((sisterMonodromyAut ^ d) ^ n) x) =
      fibreTorsionQuotientHom d x := by
  have hbase (y : FibreGroup) :
      fibreTorsionQuotientHom d ((sisterMonodromyAut ^ d) y) =
        fibreTorsionQuotientHom d y := by
    exact DFunLike.congr_fun
      (fibreTorsionQuotientHom_sisterMonodromyAut_pow d) y
  have hinv (y : FibreGroup) :
      fibreTorsionQuotientHom d ((sisterMonodromyAut ^ d)⁻¹ y) =
        fibreTorsionQuotientHom d y := by
    have h := hbase ((sisterMonodromyAut ^ d)⁻¹ y)
    simpa using h.symm
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one]
      change fibreTorsionQuotientHom d
          (((sisterMonodromyAut ^ d) ^ (n : ℤ))
            ((sisterMonodromyAut ^ d) x)) = _
      rw [ih, hbase]
  | pred n ih =>
      rw [zpow_sub_one]
      change fibreTorsionQuotientHom d
          (((sisterMonodromyAut ^ d) ^ (-(n : ℤ)))
            ((sisterMonodromyAut ^ d)⁻¹ x)) = _
      rw [ih, hinv]

theorem fibreTorsionQuotientHom_action_invariant
    (d : ℕ) (g : Multiplicative ℤ) :
    (fibreTorsionQuotientHom d).comp
        ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)) g).toMonoidHom =
      fibreTorsionQuotientHom d := by
  apply FreeGroup.ext_hom
  intro x
  rw [MonoidHom.comp_apply, zpowersHom_apply]
  exact fibreTorsionQuotientHom_sisterMonodromyAut_zpow_apply
    d g.toAdd (FreeGroup.of x)

/-- The fundamental group of the `d`-fold cyclic cover of the sister bundle,
written as `F₂ ⋊_{φᵈ} ℤ`. -/
abbrev CyclicCoverGroup (d : ℕ) :=
  FibreGroup ⋊[zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)]
    Multiplicative ℤ

theorem cyclicCoverTorsionCompatibility
    (d : ℕ) (g : Multiplicative ℤ) :
    (fibreTorsionQuotientHom d).comp
        ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)) g).toMonoidHom =
      (MulAut.conj
        ((1 : Multiplicative ℤ →* TorsionQuotient d) g)).toMonoidHom.comp
          (fibreTorsionQuotientHom d) := by
  calc
    (fibreTorsionQuotientHom d).comp
        ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)) g).toMonoidHom =
      fibreTorsionQuotientHom d :=
        fibreTorsionQuotientHom_action_invariant d g
    _ = (MulAut.conj
        ((1 : Multiplicative ℤ →* TorsionQuotient d) g)).toMonoidHom.comp
          (fibreTorsionQuotientHom d) := by
      ext x
      simp

/-- The canonical finite abelian quotient of the `d`-fold cyclic cover. -/
def cyclicCoverTorsionHom (d : ℕ) :
    CyclicCoverGroup d →* TorsionQuotient d :=
  SemidirectProduct.lift (fibreTorsionQuotientHom d) 1
    (cyclicCoverTorsionCompatibility d)

theorem cyclicCoverTorsionHom_surjective (d : ℕ) :
    Function.Surjective (cyclicCoverTorsionHom d) := by
  intro y
  obtain ⟨x, hx⟩ := fibreTorsionQuotientHom_surjective d y
  refine ⟨SemidirectProduct.inl x, ?_⟩
  simpa [cyclicCoverTorsionHom] using hx

end

end Submission.SisterBundleMappingTorus
