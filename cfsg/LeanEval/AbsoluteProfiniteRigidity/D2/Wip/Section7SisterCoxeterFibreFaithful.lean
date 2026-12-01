module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CoxeterGroupRecognition
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.TetrahedralTitsRoots
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterTitsFibreMatrices
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterHolonomyInjectivityReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCosetGeneration

@[expose] public section

/-!
# Faithfulness of the sister fibre

The four integral reflections used by the Eisenstein--Tits intertwiner form
the geometric representation of the tetrahedral Coxeter group.  We first
recognize that representation from its root-wall exchange property.  The
resulting exact Coxeter presentation is then used to certify the rank-two
free fibre inside the index-twelve sister subgroup.
-/

namespace Submission.Section7SisterCoxeterFibreFaithful

open Matrix
open Submission.TetrahedralTitsRoots

noncomputable section

/-- Coxeter matrix of the tetrahedron.  The two unjoined pairs are `01` and
`02`; all four remaining off-diagonal pairs have label three. -/
def tetrahedralCoxeterMatrix : CoxeterMatrix (Fin 4) where
  M := ![![1, 2, 2, 3],
    ![2, 1, 3, 3],
    ![2, 3, 1, 3],
    ![3, 3, 3, 1]]
  isSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal := by
    intro i
    fin_cases i <;> rfl
  off_diagonal := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- A simple integral reflection, regarded only as a permutation of the
root lattice. -/
def simplePerm (i : Fin 4) : Equiv.Perm Coordinates where
  toFun := reflect i
  invFun := reflect i
  left_inv := reflect_reflect i
  right_inv := reflect_reflect i

@[simp] theorem simplePerm_apply (i : Fin 4) (v : Coordinates) :
    simplePerm i v = reflect i v := rfl

@[simp] theorem simplePerm_inv (i : Fin 4) :
    (simplePerm i)⁻¹ = simplePerm i := by
  rfl

theorem simpleMatrix_coxeter_relation (i j : Fin 4) :
    (simpleMatrix i * simpleMatrix j) ^ tetrahedralCoxeterMatrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem simplePerm_product_pow_apply (i j : Fin 4) (n : ℕ) (v : Coordinates) :
    ((simplePerm i * simplePerm j) ^ n) v =
      ((simpleMatrix i * simpleMatrix j) ^ n) *ᵥ v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      change
        ((simplePerm i * simplePerm j) ^ n)
            (simplePerm i (simplePerm j v)) =
          ((simpleMatrix i * simpleMatrix j) ^ n *
              (simpleMatrix i * simpleMatrix j)) *ᵥ v
      rw [ih]
      simp only [simplePerm_apply, reflect, Matrix.mulVec_mulVec]

theorem simplePerm_coxeter_relation (i j : Fin 4) :
    (simplePerm i * simplePerm j) ^ tetrahedralCoxeterMatrix i j = 1 := by
  apply Equiv.ext
  intro v
  rw [simplePerm_product_pow_apply, simpleMatrix_coxeter_relation]
  simp

theorem reflect_basisRoot_apply_of_ne (i j : Fin 4) :
    i ≠ j → reflect j (basisRoot i) i = 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem tetrahedralCoxeterMatrix_prime_of_ne (i j : Fin 4) :
    i ≠ j → Nat.Prime (tetrahedralCoxeterMatrix i j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem simplePerm_mul_ne_one (i j : Fin 4) (hij : i ≠ j) :
    simplePerm i * simplePerm j ≠ 1 := by
  intro h
  have hj : simplePerm j * simplePerm j = 1 := by
    simpa only [simplePerm_inv] using inv_mul_cancel (simplePerm j)
  have hp : simplePerm i = simplePerm j := by
    calc
      simplePerm i = (simplePerm i * simplePerm j) * simplePerm j := by
        rw [mul_assoc, hj, mul_one]
      _ = simplePerm j := by rw [h, one_mul]
  have hv : simplePerm i (basisRoot i) = simplePerm j (basisRoot i) := by
    rw [hp]
  have hvi := congrFun hv i
  have hleft : simplePerm i (basisRoot i) i = -1 := by
    simp [simplePerm, basisRoot]
  have hright : simplePerm j (basisRoot i) i = 1 := by
    exact reflect_basisRoot_apply_of_ne i j hij
  omega

theorem simplePerm_product_order (i j : Fin 4) :
    orderOf (simplePerm i * simplePerm j) =
      tetrahedralCoxeterMatrix i j := by
  by_cases hij : i = j
  · subst j
    rw [show tetrahedralCoxeterMatrix i i = 1 by
      exact tetrahedralCoxeterMatrix.diagonal i]
    apply orderOf_eq_one_iff.mpr
    apply Equiv.ext
    intro v
    exact reflect_reflect i v
  · have hne := simplePerm_mul_ne_one i j hij
    have hp := tetrahedralCoxeterMatrix_prime_of_ne i j hij
    letI : Fact (Nat.Prime (tetrahedralCoxeterMatrix i j)) := ⟨hp⟩
    exact orderOf_eq_prime (simplePerm_coxeter_relation i j) hne

/-- The canonical homomorphism from the abstract tetrahedral Coxeter group
to its integral reflection permutations. -/
def tetrahedralTitsHom : tetrahedralCoxeterMatrix.Group →*
    Equiv.Perm Coordinates :=
  tetrahedralCoxeterMatrix.toCoxeterSystem.lift
    ⟨simplePerm, simplePerm_coxeter_relation⟩

@[simp] theorem tetrahedralTitsHom_simple (i : Fin 4) :
    tetrahedralTitsHom (tetrahedralCoxeterMatrix.simple i) = simplePerm i :=
  tetrahedralCoxeterMatrix.toCoxeterSystem.lift_apply_simple
    simplePerm_coxeter_relation i

/-- The image of the integral Tits representation, equipped with the
pre-Coxeter structure coming from its four simple reflections. -/
def tetrahedralPreCoxeter :
    PreCoxeterSystem tetrahedralCoxeterMatrix tetrahedralTitsHom.range where
  hom := tetrahedralTitsHom.rangeRestrict
  surjective_hom := tetrahedralTitsHom.rangeRestrict_surjective
  orderOf_eq i j := by
    rw [Subgroup.orderOf_mk]
    change tetrahedralCoxeterMatrix i j =
      orderOf (tetrahedralTitsHom (tetrahedralCoxeterMatrix.simple i) *
        tetrahedralTitsHom (tetrahedralCoxeterMatrix.simple j))
    rw [tetrahedralTitsHom_simple, tetrahedralTitsHom_simple,
      simplePerm_product_order]
  hom_simple_ne_one i := by
    intro h
    have hcoe := congrArg Subtype.val h
    simp only [MonoidHom.coe_rangeRestrict, tetrahedralTitsHom_simple,
      Subgroup.coe_one] at hcoe
    have hv := Equiv.congr_fun hcoe (basisRoot i)
    have hi : simplePerm i (basisRoot i) i = -1 := by
      simp [simplePerm, basisRoot]
    have hone : (1 : Equiv.Perm Coordinates) (basisRoot i) i = 1 := by
      simp [basisRoot]
    have := congrFun hv i
    rw [hi, hone] at this
    omega

/-- The integral polar form associated to `rootQuadratic`. -/
def rootPairing (v w : Coordinates) : ℤ :=
  rootQuadratic (v + w) - rootQuadratic v - rootQuadratic w

theorem rootPairing_coordinates (v w : Coordinates) :
    rootPairing v w =
      2 * v 0 * w 0 + 2 * v 1 * w 1 +
      2 * v 2 * w 2 + 2 * v 3 * w 3 -
      v 0 * w 3 - v 3 * w 0 - v 1 * w 2 - v 2 * w 1 -
      v 1 * w 3 - v 3 * w 1 - v 2 * w 3 - v 3 * w 2 := by
  simp only [rootPairing, rootQuadratic, Pi.add_apply]
  ring

theorem reflect_add (i : Fin 4) (v w : Coordinates) :
    reflect i (v + w) = reflect i v + reflect i w := by
  simp only [reflect, Matrix.mulVec_add]

theorem rootPairing_reflect (i : Fin 4) (v w : Coordinates) :
    rootPairing (reflect i v) (reflect i w) = rootPairing v w := by
  unfold rootPairing
  rw [← reflect_add, rootQuadratic_reflect, rootQuadratic_reflect,
    rootQuadratic_reflect]

/-- A simple reflection is reflection in its displayed integral root. -/
theorem reflect_eq_sub_rootPairing (i : Fin 4) (v : Coordinates) :
    reflect i v = v - rootPairing v (basisRoot i) • basisRoot i := by
  fin_cases i
  · change reflect 0 v = v - rootPairing v (basisRoot 0) • basisRoot 0
    rw [reflect_zero_coordinates, rootPairing_coordinates]
    funext j
    fin_cases j <;> simp [basisRoot] <;> ring
  · change reflect 1 v = v - rootPairing v (basisRoot 1) • basisRoot 1
    rw [reflect_one_coordinates, rootPairing_coordinates]
    funext j
    fin_cases j <;> simp [basisRoot] <;> ring
  · change reflect 2 v = v - rootPairing v (basisRoot 2) • basisRoot 2
    rw [reflect_two_coordinates, rootPairing_coordinates]
    funext j
    fin_cases j <;> simp [basisRoot] <;> ring
  · change reflect 3 v = v - rootPairing v (basisRoot 3) • basisRoot 3
    rw [reflect_three_coordinates, rootPairing_coordinates]
    funext j
    fin_cases j <;> simp [basisRoot] <;> ring

/-- The permutation represented by a word of simple reflections. -/
def wordPerm (w : List (Fin 4)) : Equiv.Perm Coordinates :=
  tetrahedralTitsHom
    (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd w)

@[simp] theorem wordPerm_nil : wordPerm [] = 1 := by
  simp [wordPerm, CoxeterSystem.wordProd_nil]

@[simp] theorem wordPerm_cons (i : Fin 4) (w : List (Fin 4)) :
    wordPerm (i :: w) = simplePerm i * wordPerm w := by
  simp [wordPerm, CoxeterSystem.wordProd_cons]

@[simp] theorem wordPerm_append (u v : List (Fin 4)) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm, CoxeterSystem.wordProd_append]

@[simp] theorem wordPerm_reverse (w : List (Fin 4)) :
    wordPerm w.reverse = (wordPerm w)⁻¹ := by
  simp [wordPerm, CoxeterSystem.wordProd_reverse]

theorem wordPerm_add (w : List (Fin 4)) (v₁ v₂ : Coordinates) :
    wordPerm w (v₁ + v₂) = wordPerm w v₁ + wordPerm w v₂ := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [wordPerm_cons, Equiv.Perm.mul_apply, simplePerm_apply]
      rw [ih, reflect_add]

theorem wordPerm_neg (w : List (Fin 4)) (v : Coordinates) :
    wordPerm w (-v) = -(wordPerm w v) := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [wordPerm_cons, Equiv.Perm.mul_apply, simplePerm_apply]
      rw [ih]
      change simpleMatrix i *ᵥ (-wordPerm w v) =
        -(simpleMatrix i *ᵥ wordPerm w v)
      exact Matrix.mulVec_neg _ _

theorem wordPerm_sub (w : List (Fin 4)) (v₁ v₂ : Coordinates) :
    wordPerm w (v₁ - v₂) = wordPerm w v₁ - wordPerm w v₂ := by
  simpa [sub_eq_add_neg, wordPerm_neg] using wordPerm_add w v₁ (-v₂)

theorem wordPerm_int_smul (w : List (Fin 4)) (a : ℤ) (v : Coordinates) :
    wordPerm w (a • v) = a • wordPerm w v := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [wordPerm_cons, Equiv.Perm.mul_apply, simplePerm_apply]
      rw [ih]
      exact Matrix.mulVec_smul _ _ _

theorem rootQuadratic_wordPerm (w : List (Fin 4)) (v : Coordinates) :
    rootQuadratic (wordPerm w v) = rootQuadratic v := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [wordPerm_cons, Equiv.Perm.mul_apply, simplePerm_apply]
      rw [rootQuadratic_reflect, ih]

theorem rootPairing_wordPerm (w : List (Fin 4)) (v₁ v₂ : Coordinates) :
    rootPairing (wordPerm w v₁) (wordPerm w v₂) = rootPairing v₁ v₂ := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [wordPerm_cons, Equiv.Perm.mul_apply, simplePerm_apply]
      rw [rootPairing_reflect, ih]

theorem rootPairing_neg_right (v₁ v₂ : Coordinates) :
    rootPairing v₁ (-v₂) = -rootPairing v₁ v₂ := by
  rw [rootPairing_coordinates, rootPairing_coordinates]
  simp only [Pi.neg_apply]
  ring

/-- Conjugating a simple reflection transports its root; changing the
sign of the root does not change the reflection. -/
theorem wordPerm_conj_simple_of_root_eq_or_neg
    (w : List (Fin 4)) (i j : Fin 4)
    (hroot : wordPerm w (basisRoot i) = basisRoot j ∨
      wordPerm w (basisRoot i) = -basisRoot j) :
    wordPerm w * simplePerm i * (wordPerm w)⁻¹ = simplePerm j := by
  apply Equiv.ext
  intro x
  let y : Coordinates := (wordPerm w)⁻¹ x
  have hy : wordPerm w y = x := by
    exact (wordPerm w).apply_symm_apply x
  have hpair := rootPairing_wordPerm w y (basisRoot i)
  simp only [Equiv.Perm.mul_apply, simplePerm_apply]
  rw [reflect_eq_sub_rootPairing, wordPerm_sub, wordPerm_int_smul, hy]
  rcases hroot with hroot | hroot
  · have hpair' : rootPairing y (basisRoot i) =
        rootPairing x (basisRoot j) := by
      rw [← hpair, hy, hroot]
    rw [hroot]
    change x - rootPairing y (basisRoot i) • basisRoot j = reflect j x
    rw [hpair', reflect_eq_sub_rootPairing]
  · have hpair' : rootPairing y (basisRoot i) =
        -rootPairing x (basisRoot j) := by
      rw [← hpair, hy, hroot, rootPairing_neg_right]
    rw [hroot]
    change x - rootPairing y (basisRoot i) • (-basisRoot j) = reflect j x
    rw [hpair', reflect_eq_sub_rootPairing]
    simp

theorem rootQuadratic_neg (v : Coordinates) :
    rootQuadratic (-v) = rootQuadratic v := by
  simp only [rootQuadratic, Pi.neg_apply]
  ring

/-- A positive integral root is a norm-one vector in the closed positive
coordinate cone. -/
def PositiveRoot := {v : Coordinates // Nonnegative v ∧ rootQuadratic v = 1}

theorem nonnegative_neg_of_nonpositive {v : Coordinates} (hv : Nonpositive v) :
    Nonnegative (-v) := by
  intro i
  simpa using neg_nonneg.mpr (hv i)

/-- The unique positive representative of a norm-one root, modulo sign. -/
noncomputable def canonicalRoot (v : Coordinates)
    (hq : rootQuadratic v = 1) : PositiveRoot := by
  classical
  by_cases hv : Nonnegative v
  · exact ⟨v, hv, hq⟩
  · exact
      ⟨-v,
        nonnegative_neg_of_nonpositive
          ((signCoherent_of_rootQuadratic_eq_one v hq).resolve_left hv),
        by rw [rootQuadratic_neg, hq]⟩

theorem canonicalRoot_coe_eq_self_or_neg (v : Coordinates)
    (hq : rootQuadratic v = 1) :
    (canonicalRoot v hq).1 = v ∨ (canonicalRoot v hq).1 = -v := by
  classical
  by_cases hv : Nonnegative v
  · left
    simp [canonicalRoot, hv]
  · right
    simp [canonicalRoot, hv]

theorem PositiveRoot.eq_of_coe_eq_or_neg (v w : PositiveRoot)
    (h : v.1 = w.1 ∨ v.1 = -w.1) : v = w := by
  rcases h with h | h
  · exact Subtype.ext h
  · exfalso
    have hvzero : v.1 = 0 := by
      funext i
      have hv := v.property.1 i
      have hw := w.property.1 i
      have hi := congrFun h i
      simp only [Pi.neg_apply] at hi
      apply le_antisymm
      · rw [hi]
        exact neg_nonpos.mpr hw
      · exact hv
    have hq := v.property.2
    rw [hvzero] at hq
    norm_num [rootQuadratic] at hq

theorem canonicalRoot_eq_iff_eq_or_neg
    (v w : Coordinates) (hv : rootQuadratic v = 1)
    (hw : rootQuadratic w = 1) :
    canonicalRoot v hv = canonicalRoot w hw ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    have hcoe := congrArg Subtype.val h
    rcases canonicalRoot_coe_eq_self_or_neg v hv with hv' | hv'
    · rcases canonicalRoot_coe_eq_self_or_neg w hw with hw' | hw'
      · left
        rw [hv', hw'] at hcoe
        exact hcoe
      · right
        rw [hv', hw'] at hcoe
        exact hcoe
    · rcases canonicalRoot_coe_eq_self_or_neg w hw with hw' | hw'
      · right
        rw [hv', hw'] at hcoe
        have := congrArg Neg.neg hcoe
        simpa using this
      · left
        rw [hv', hw'] at hcoe
        exact neg_injective hcoe
  · intro h
    apply PositiveRoot.eq_of_coe_eq_or_neg
    rcases canonicalRoot_coe_eq_self_or_neg v hv with hv' | hv'
    · rcases canonicalRoot_coe_eq_self_or_neg w hw with hw' | hw'
      · rcases h with h | h
        · left
          rw [hv', hw']
          exact h
        · right
          rw [hv', hw']
          exact h
      · rcases h with h | h
        · right
          rw [hv', hw']
          simpa using h
        · left
          rw [hv', hw']
          exact h
    · rcases canonicalRoot_coe_eq_self_or_neg w hw with hw' | hw'
      · rcases h with h | h
        · right
          rw [hv', hw']
          exact congrArg Neg.neg h
        · left
          rw [hv', hw']
          simpa using congrArg Neg.neg h
      · rcases h with h | h
        · left
          rw [hv', hw']
          exact congrArg Neg.neg h
        · right
          rw [hv', hw']
          simpa using congrArg Neg.neg h

@[simp] theorem canonicalRoot_coe (v : PositiveRoot) :
    canonicalRoot v.1 v.property.2 = v := by
  apply PositiveRoot.eq_of_coe_eq_or_neg
  exact canonicalRoot_coe_eq_self_or_neg v.1 v.property.2

/-- A simple root, with its positivity and norm bundled. -/
def basisPositiveRoot (i : Fin 4) : PositiveRoot :=
  ⟨basisRoot i, by
    constructor
    · intro j
      by_cases h : j = i <;> simp [basisRoot, h]
    · exact rootQuadratic_basisRoot i⟩

@[simp] theorem basisPositiveRoot_coe (i : Fin 4) :
    (basisPositiveRoot i).1 = basisRoot i := rfl

theorem reflect_neg (i : Fin 4) (v : Coordinates) :
    reflect i (-v) = -reflect i v := by
  change simpleMatrix i *ᵥ (-v) = -(simpleMatrix i *ᵥ v)
  exact Matrix.mulVec_neg _ _

/-- The action of a simple reflection on positive roots, where a negative
root is replaced by its positive representative. -/
noncomputable def rootStep (i : Fin 4) (v : PositiveRoot) : PositiveRoot :=
  canonicalRoot (reflect i v.1) (by
    rw [rootQuadratic_reflect, v.property.2])

@[simp] theorem rootStep_basis (i : Fin 4) :
    rootStep i (basisPositiveRoot i) = basisPositiveRoot i := by
  change canonicalRoot (reflect i (basisRoot i)) _ = basisPositiveRoot i
  calc
    canonicalRoot (reflect i (basisRoot i)) _ =
        canonicalRoot (basisRoot i) (rootQuadratic_basisRoot i) := by
      apply (canonicalRoot_eq_iff_eq_or_neg _ _ _ _).2
      right
      exact reflect_basisRoot i
    _ = basisPositiveRoot i := canonicalRoot_coe (basisPositiveRoot i)

theorem rootStep_coe_of_ne (i : Fin 4) (v : PositiveRoot)
    (hne : v ≠ basisPositiveRoot i) :
    (rootStep i v).1 = reflect i v.1 := by
  have hne' : v.1 ≠ basisRoot i := by
    intro h
    apply hne
    exact Subtype.ext h
  have hp : Nonnegative (reflect i v.1) :=
    nonnegative_reflect_of_ne_basisRoot i v.1 v.property.1
      v.property.2 hne'
  simp [rootStep, canonicalRoot, hp]

@[simp] theorem rootStep_involutive (i : Fin 4) (v : PositiveRoot) :
    rootStep i (rootStep i v) = v := by
  change canonicalRoot
      (reflect i (canonicalRoot (reflect i v.1) _).1) _ = v
  calc
    canonicalRoot (reflect i (canonicalRoot (reflect i v.1) _).1) _ =
        canonicalRoot v.1 v.property.2 := by
      apply (canonicalRoot_eq_iff_eq_or_neg _ _ _ _).2
      rcases canonicalRoot_coe_eq_self_or_neg (reflect i v.1) _ with h | h
      · left
        rw [h, reflect_reflect]
      · right
        rw [h, reflect_neg, reflect_reflect]
    _ = v := canonicalRoot_coe v

theorem rootStep_injective (i : Fin 4) : Function.Injective (rootStep i) := by
  intro v w h
  have := congrArg (rootStep i) h
  simpa using this

theorem rootStep_canonicalRoot (i : Fin 4) (v : Coordinates)
    (hv : rootQuadratic v = 1) :
    rootStep i (canonicalRoot v hv) =
      canonicalRoot (reflect i v) (by rw [rootQuadratic_reflect, hv]) := by
  unfold rootStep
  apply (canonicalRoot_eq_iff_eq_or_neg _ _ _ _).2
  rcases canonicalRoot_coe_eq_self_or_neg v hv with h | h
  · left
    rw [h]
  · right
    rw [h, reflect_neg]

/-- Root walls crossed by a word, in the coordinates of the initial
fundamental chamber. -/
noncomputable def wallRoots : List (Fin 4) → List PositiveRoot
  | [] => []
  | i :: w => basisPositiveRoot i :: (wallRoots w).map (rootStep i)

@[simp] theorem wallRoots_nil : wallRoots [] = [] := rfl

@[simp] theorem wallRoots_cons (i : Fin 4) (w : List (Fin 4)) :
    wallRoots (i :: w) =
      basisPositiveRoot i :: (wallRoots w).map (rootStep i) := rfl

@[simp] theorem wallRoots_length (w : List (Fin 4)) :
    (wallRoots w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

theorem PositiveRoot.not_nonpositive (v : PositiveRoot) :
    ¬ Nonpositive v.1 := by
  intro hn
  have hvzero : v.1 = 0 := by
    funext i
    exact le_antisymm (hn i) (v.property.1 i)
  have hq := v.property.2
  rw [hvzero] at hq
  norm_num [rootQuadratic] at hq

/-- A positive root is an inversion of a word if the inverse word sends it
to the negative cone. -/
def IsInversion (w : List (Fin 4)) (v : PositiveRoot) : Prop :=
  Nonpositive (wordPerm w.reverse v.1)

/-- Every inversion has to be crossed somewhere by the word. -/
theorem inversion_mem_wallRoots (w : List (Fin 4)) (v : PositiveRoot)
    (hv : IsInversion w v) : v ∈ wallRoots w := by
  induction w generalizing v with
  | nil =>
      simp only [IsInversion, List.reverse_nil, wordPerm_nil,
        Equiv.Perm.one_apply] at hv
      exact (v.not_nonpositive hv).elim
  | cons i w ih =>
      by_cases hvi : v = basisPositiveRoot i
      · simp [hvi]
      · right
        have hvi' : v.1 ≠ basisRoot i := by
          intro h
          apply hvi
          exact Subtype.ext h
        have hp : Nonnegative (reflect i v.1) :=
          nonnegative_reflect_of_ne_basisRoot i v.1 v.property.1
            v.property.2 hvi'
        have hstep : (rootStep i v).1 = reflect i v.1 := by
          exact rootStep_coe_of_ne i v hvi
        have htail : IsInversion w (rootStep i v) := by
          unfold IsInversion at hv ⊢
          simp only [List.reverse_cons, wordPerm_append,
            Equiv.Perm.mul_apply, wordPerm_cons, wordPerm_nil,
            Equiv.Perm.one_apply, mul_one, simplePerm_apply] at hv
          rw [hstep]
          exact hv
        exact List.mem_map.mpr ⟨rootStep i v, ih (rootStep i v) htail,
          rootStep_involutive i v⟩

/-- If no wall is crossed twice, every crossed wall separates the final
chamber from the fundamental chamber. -/
theorem mem_wallRoots_isInversion_of_nodup
    (w : List (Fin 4)) (hn : (wallRoots w).Nodup)
    (v : PositiveRoot) (hv : v ∈ wallRoots w) : IsInversion w v := by
  induction w generalizing v with
  | nil => simp at hv
  | cons i w ih =>
      have hn' := List.nodup_cons.mp hn
      have hhead : basisPositiveRoot i ∉ (wallRoots w).map (rootStep i) := hn'.1
      have hnmap : ((wallRoots w).map (rootStep i)).Nodup := hn'.2
      have hnw : (wallRoots w).Nodup :=
        (List.nodup_map_iff (rootStep_injective i)).mp hnmap
      simp only [wallRoots_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · have hnot : ¬ IsInversion w (basisPositiveRoot i) := by
          intro hinv
          apply hhead
          exact List.mem_map.mpr
            ⟨basisPositiveRoot i,
              inversion_mem_wallRoots w (basisPositiveRoot i) hinv,
              rootStep_basis i⟩
        have hq : rootQuadratic
            (wordPerm w.reverse (basisRoot i)) = 1 := by
          rw [rootQuadratic_wordPerm, rootQuadratic_basisRoot]
        have hp : Nonnegative (wordPerm w.reverse (basisRoot i)) := by
          rcases signCoherent_of_rootQuadratic_eq_one _ hq with hp | hp
          · exact hp
          · exact (hnot hp).elim
        unfold IsInversion
        simp only [List.reverse_cons, wordPerm_append,
          Equiv.Perm.mul_apply, wordPerm_cons, wordPerm_nil, mul_one,
          simplePerm_apply]
        change Nonpositive (wordPerm w.reverse (reflect i (basisRoot i)))
        rw [reflect_basisRoot, wordPerm_neg]
        intro j
        exact neg_nonpos.mpr (hp j)
      · obtain ⟨s, hs, hstep⟩ := List.mem_map.mp hv
        have hsne : s ≠ basisPositiveRoot i := by
          intro hsbase
          subst s
          have hvbase : v = basisPositiveRoot i := by
            simpa using hstep.symm
          subst v
          exact hhead (by simpa only [rootStep_basis] using hv)
        have hvne : v ≠ basisPositiveRoot i := by
          intro hvbase
          have heq : rootStep i s = rootStep i (basisPositiveRoot i) := by
            rw [hstep, hvbase, rootStep_basis]
          exact hsne (rootStep_injective i heq)
        have hstepcoe := congrArg Subtype.val hstep
        rw [rootStep_coe_of_ne i s hsne] at hstepcoe
        have hsinv := ih hnw s hs
        unfold IsInversion at hsinv ⊢
        simp only [List.reverse_cons, wordPerm_append,
          Equiv.Perm.mul_apply, wordPerm_cons, wordPerm_nil, mul_one,
          simplePerm_apply]
        rw [← hstepcoe, reflect_reflect]
        exact hsinv

/-- Membership in the wall list supplies the prefix and the simple root
whose transported wall it is. -/
theorem mem_wallRoots_decompose (w : List (Fin 4)) (v : PositiveRoot)
    (hv : v ∈ wallRoots w) :
    ∃ (u : List (Fin 4)) (i : Fin 4) (z : List (Fin 4)),
      w = u ++ i :: z ∧
      canonicalRoot (wordPerm u (basisRoot i)) (by
        rw [rootQuadratic_wordPerm, rootQuadratic_basisRoot]) = v := by
  induction w generalizing v with
  | nil => simp at hv
  | cons i w ih =>
      simp only [wallRoots_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · refine ⟨[], i, w, by simp, ?_⟩
        simpa using canonicalRoot_coe (basisPositiveRoot i)
      · obtain ⟨r, hr, hrv⟩ := List.mem_map.mp hv
        obtain ⟨u, j, z, hword, hroot⟩ := ih r hr
        refine ⟨i :: u, j, z, ?_, ?_⟩
        · simp [hword]
        · calc
            canonicalRoot (wordPerm (i :: u) (basisRoot j)) _ =
                rootStep i
                  (canonicalRoot (wordPerm u (basisRoot j)) (by
                    rw [rootQuadratic_wordPerm, rootQuadratic_basisRoot])) := by
              symm
              simpa only [wordPerm_cons, Equiv.Perm.mul_apply,
                simplePerm_apply] using
                rootStep_canonicalRoot i (wordPerm u (basisRoot j)) (by
                  rw [rootQuadratic_wordPerm, rootQuadratic_basisRoot])
            _ = rootStep i r := congrArg (rootStep i) hroot
            _ = v := hrv

/-- Crossing the wall of a new left generator identifies the letter which
the exchange property deletes. -/
theorem exchange_of_basis_mem_wallRoots (w : List (Fin 4)) (b : Fin 4)
    (hmem : basisPositiveRoot b ∈ wallRoots w) :
    ∃ (k : ℕ) (_ : k < w.length),
      wordPerm (b :: w) = wordPerm (w.eraseIdx k) := by
  obtain ⟨u, i, z, hword, hroot⟩ :=
    mem_wallRoots_decompose w (basisPositiveRoot b) hmem
  subst w
  refine ⟨u.length, by simp, ?_⟩
  have hcanon :
      canonicalRoot (wordPerm u (basisRoot i)) (by
        rw [rootQuadratic_wordPerm, rootQuadratic_basisRoot]) =
        canonicalRoot (basisRoot b) (rootQuadratic_basisRoot b) := by
    calc
      canonicalRoot (wordPerm u (basisRoot i)) _ =
          basisPositiveRoot b := hroot
      _ = canonicalRoot (basisRoot b) (rootQuadratic_basisRoot b) :=
        (canonicalRoot_coe (basisPositiveRoot b)).symm
  have hraw : wordPerm u (basisRoot i) = basisRoot b ∨
      wordPerm u (basisRoot i) = -basisRoot b :=
    (canonicalRoot_eq_iff_eq_or_neg _ _ _ _).mp hcanon
  have hconj := wordPerm_conj_simple_of_root_eq_or_neg u i b hraw
  have herase : (u ++ i :: z).eraseIdx u.length = u ++ z := by
    simp [List.eraseIdx_eq_take_drop_succ]
  rw [herase]
  simp only [wordPerm_cons, wordPerm_append]
  have hself : simplePerm i * simplePerm i = 1 := by
    apply Equiv.ext
    intro v
    exact reflect_reflect i v
  calc
    simplePerm b * (wordPerm u * (simplePerm i * wordPerm z)) =
        (wordPerm u * simplePerm i * (wordPerm u)⁻¹) *
          (wordPerm u * (simplePerm i * wordPerm z)) := by rw [hconj]
    _ = wordPerm u * (simplePerm i * simplePerm i) * wordPerm z := by
      group
    _ = wordPerm u * wordPerm z := by rw [hself, mul_one]

/-- A word with no repeated crossed wall has length no greater than any
other word representing the same permutation. -/
theorem length_le_of_nodup_wallRoots_of_wordPerm_eq
    {u v : List (Fin 4)} (hu : (wallRoots u).Nodup)
    (huv : wordPerm u = wordPerm v) : u.length ≤ v.length := by
  classical
  have hsubset : (wallRoots u).toFinset ⊆ (wallRoots v).toFinset := by
    intro r hr
    have hr' : r ∈ wallRoots u := by simpa using hr
    have hinv : IsInversion u r :=
      mem_wallRoots_isInversion_of_nodup u hu r hr'
    have hinv' : IsInversion v r := by
      unfold IsInversion at hinv ⊢
      simpa only [wordPerm_reverse, huv] using hinv
    have hr'' := inversion_mem_wallRoots v r hinv'
    simpa using hr''
  calc
    u.length = (wallRoots u).length := (wallRoots_length u).symm
    _ = (wallRoots u).toFinset.card :=
      (List.toFinset_card_of_nodup hu).symm
    _ ≤ (wallRoots v).toFinset.card := Finset.card_le_card hsubset
    _ ≤ (wallRoots v).length := List.toFinset_card_le (wallRoots v)
    _ = v.length := wallRoots_length v

@[simp] theorem tetrahedralPreCoxeter_hom_wordProd_coe
    (w : List (Fin 4)) :
    (tetrahedralPreCoxeter.hom
      (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd w)).1 = wordPerm w :=
  rfl

/-- A word which is shortest in the image cannot cross one root wall
twice. -/
theorem nodup_wallRoots_of_isReduced {w : List (Fin 4)}
    (hw : tetrahedralPreCoxeter.IsReduced w) : (wallRoots w).Nodup := by
  induction w with
  | nil => simp
  | cons i w ih =>
      have htail : tetrahedralPreCoxeter.IsReduced w := by
        have hdrop := hw.drop 1
        simpa using hdrop
      have hnw : (wallRoots w).Nodup := ih htail
      rw [wallRoots_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨r, hr, hri⟩ := List.mem_map.mp hmem
        have hrbasis : r = basisPositiveRoot i := by
          apply rootStep_injective i
          simpa using hri
        subst r
        obtain ⟨k, hk, hex⟩ := exchange_of_basis_mem_wallRoots w i hr
        have himage :
            tetrahedralPreCoxeter.hom
                (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd (i :: w)) =
              tetrahedralPreCoxeter.hom
                (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd
                  (w.eraseIdx k)) := by
          apply Subtype.ext
          simpa using hex
        have hwlen :
            tetrahedralPreCoxeter.length
                (tetrahedralPreCoxeter.hom
                  (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd (i :: w))) =
              (i :: w).length := hw
        rw [himage] at hwlen
        have hle := tetrahedralPreCoxeter.length_wordProd_le (w.eraseIdx k)
        have herase := List.length_eraseIdx_add_one hk
        simp only [List.length_cons] at hwlen
        omega
      · exact (List.nodup_map_iff (rootStep_injective i)).2 hnw

/-- The root-wall action satisfies the exchange property. -/
theorem tetrahedralPreCoxeter_exchangeProperty :
    tetrahedralPreCoxeter.ExchangeProperty := by
  intro w hw b hshort
  have hnw : (wallRoots w).Nodup := nodup_wallRoots_of_isReduced hw
  by_cases hmem : basisPositiveRoot b ∈ wallRoots w
  · obtain ⟨k, hk, heq⟩ := exchange_of_basis_mem_wallRoots w b hmem
    refine ⟨k, hk, ?_⟩
    apply Subtype.ext
    simpa using heq
  · have hncons : (wallRoots (b :: w)).Nodup := by
      rw [wallRoots_cons, List.nodup_cons]
      constructor
      · intro hhead
        obtain ⟨r, hr, hrb⟩ := List.mem_map.mp hhead
        have hrbasis : r = basisPositiveRoot b := by
          apply rootStep_injective b
          simpa using hrb
        exact hmem (hrbasis ▸ hr)
      · exact (List.nodup_map_iff (rootStep_injective b)).2 hnw
    obtain ⟨v, hvlen, hveq⟩ := tetrahedralPreCoxeter.exists_reduced_word
      (tetrahedralPreCoxeter.hom
        (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd (b :: w)))
    have hperm : wordPerm (b :: w) = wordPerm v := by
      have hcoe := congrArg Subtype.val hveq
      simpa using hcoe.symm
    have hlower : (b :: w).length ≤ v.length :=
      length_le_of_nodup_wallRoots_of_wordPerm_eq hncons hperm
    have hvshort : v.length ≤ w.length := by
      calc
        v.length = tetrahedralPreCoxeter.length
            (tetrahedralPreCoxeter.hom
              (tetrahedralCoxeterMatrix.toCoxeterSystem.wordProd (b :: w))) :=
          hvlen
        _ ≤ w.length := hshort
    simp only [List.length_cons] at hlower
    omega

/-- Faithfulness of the integral Tits representation of the tetrahedral
Coxeter group. -/
theorem tetrahedralTitsHom_injective : Function.Injective tetrahedralTitsHom := by
  intro x y hxy
  apply tetrahedralPreCoxeter.injective_hom_of_exchangeProperty
    tetrahedralPreCoxeter_exchangeProperty
  apply Subtype.ext
  exact hxy

end

end Submission.Section7SisterCoxeterFibreFaithful
