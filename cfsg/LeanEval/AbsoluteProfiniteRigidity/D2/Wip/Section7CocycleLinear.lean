module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SchreierCocycle
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7Presentation
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Reflected linear algebra for the low-index Schreier calculations

The low-index part of Section 7 repeatedly has the same shape.  A cocycle
on three generators gives `3 * d` coordinates.  The six presentation
relators give a homogeneous linear system, and a small matrix certificate
expresses every solution as a coboundary plus at most one residual
parameter.  This file supplies the model-independent definitions and the
certificate checker.  The certificates themselves live beside the explicit
permutation models.
-/

namespace Submission.Section7CocycleLinear

open scoped BigOperators

noncomputable section

universe u v

/-- An exponent-`p` commutative group, written additively, is naturally a
module over `ZMod p`. -/
noncomputable abbrev additiveZModModuleOfPowEqOne
    {A : Type v} [CommGroup A] (p : ℕ)
    (hpow : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) :=
  AddCommGroup.zmodModule fun a ↦ by
    apply Additive.toMul.injective
    simpa using hpow a.toMul

theorem toMul_smul_mem_zpowers
    {A : Type v} [CommGroup A] {p : ℕ}
    [Module (ZMod p) (Additive A)]
    (r : Additive A) (a : ZMod p) :
    Additive.toMul (a • r) ∈ Subgroup.zpowers r.toMul := by
  have hadd : a • r ∈ AddSubgroup.zmultiples r :=
    zmod_smul_mem (K := AddSubgroup.zmultiples r)
      (AddSubgroup.mem_zmultiples r) a
  have himage :
      Additive.ofMul '' (Subgroup.zpowers r.toMul : Set A) =
        (AddSubgroup.zmultiples r : Set (Additive A)) := by
    simpa using
      (ofMul_image_zpowers_eq_zmultiples_ofMul (x := r.toMul))
  change a • r ∈ (AddSubgroup.zmultiples r : Set (Additive A)) at hadd
  rw [← himage] at hadd
  rcases hadd with ⟨x, hx, hxa⟩
  have hxa' := congrArg Additive.toMul hxa
  simpa [← hxa'] using hx

theorem natCard_le_of_surjective_range_le_zpowers
    {H : Type u} {A : Type v} [Group H] [CommGroup A] [Finite A]
    {p : ℕ} (hp : 2 ≤ p) (hpow : ∀ a : A, a ^ p = 1)
    (q : H →* A) (hq : Function.Surjective q) (r : A)
    (hrange : MonoidHom.range q ≤ Subgroup.zpowers r) :
    Nat.card A ≤ p := by
  have htop : Subgroup.zpowers r = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨x, rfl⟩ := hq a
    exact hrange ⟨x, rfl⟩
  have hcard : Nat.card A = orderOf r :=
    (orderOf_eq_card_of_zpowers_eq_top htop).symm
  rw [hcard]
  exact Nat.le_of_dvd (by omega)
    (orderOf_dvd_of_pow_eq_one (hpow r))

/-- If the generator values of a Schreier cocycle are coboundaries modulo
a subgroup `K`, then the whole image of the stabilizer lies in `K`.  This
is the one-dimensional variant of the usual coboundary argument. -/
theorem range_le_of_generator_cocycle_mod_subgroup
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] (o : T) (S : Set G)
    (hS : Subgroup.closure S = ⊤)
    (q : MulAction.stabilizer G o →* A)
    (K : Subgroup A) (b : T → A)
    (hgenerator : ∀ g ∈ S, ∀ a : T,
      q (Section7SchreierCocycle.schreierCocycle o g a) *
          (b (g • a) * (b a)⁻¹)⁻¹ ∈ K) :
    MonoidHom.range q ≤ K := by
  let P : Subgroup G :=
    { carrier := {g | ∀ a : T,
          q (Section7SchreierCocycle.schreierCocycle o g a) *
              (b (g • a) * (b a)⁻¹)⁻¹ ∈ K}
      one_mem' := by
        intro a
        simp
      mul_mem' := by
        intro g h hg hh a
        rw [Section7SchreierCocycle.schreierCocycle_mul, map_mul,
          mul_smul]
        have hga := hg (h • a)
        have hha := hh a
        convert K.mul_mem hga hha using 1
        apply Additive.ofMul.injective
        simp
        abel
      inv_mem' := by
        intro g hg a
        rw [Section7SchreierCocycle.schreierCocycle_inv, map_inv]
        have hga := K.inv_mem (hg (g⁻¹ • a))
        convert hga using 1
        · apply Additive.ofMul.injective
          simp [smul_inv_smul]
          abel }
  have hSP : S ⊆ P := by
    intro g hg
    exact hgenerator g hg
  have hP : P = ⊤ := by
    apply top_unique
    rw [← hS, Subgroup.closure_le]
    exact hSP
  intro y hy
  rcases hy with ⟨h, rfl⟩
  have hh : (h : G) ∈ P := by
    rw [hP]
    exact Subgroup.mem_top _
  have hfix : (h : G) • o = o :=
    MulAction.mem_stabilizer_iff.mp h.property
  have hbase := hh o
  simpa [hfix] using hbase

/-- A rectangular scalar matrix acting on a vector with values in an
arbitrary module. -/
def matrixApply {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {m n : Type*} [Fintype n]
    (M : Matrix m n R) (x : n → V) : m → V :=
  fun i ↦ ∑ j, M i j • x j

theorem matrixApply_add {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {m n : Type*} [Fintype n]
    (A B : Matrix m n R) (x : n → V) :
    matrixApply (A + B) x = matrixApply A x + matrixApply B x := by
  funext i
  simp [matrixApply, add_smul, Finset.sum_add_distrib]

theorem matrixApply_mul {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n R) (B : Matrix n k R) (x : k → V) :
    matrixApply (A * B) x = matrixApply A (matrixApply B x) := by
  funext i
  simp only [matrixApply, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem matrixApply_one {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {n : Type*} [Fintype n] [DecidableEq n] (x : n → V) :
    matrixApply (1 : Matrix n n R) x = x := by
  classical
  funext i
  simp [matrixApply, Matrix.one_apply]

theorem matrixApply_zero {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {m n : Type*} [Fintype n] :
    matrixApply (0 : Matrix m n R) (0 : n → V) = 0 := by
  funext i
  simp [matrixApply]

/-- A checked matrix identity is a coefficient-independent exactness
certificate.  In particular, it remains valid after replacing the scalar
field by any module over it. -/
theorem exists_parameters_of_certificate
    {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V]
    {coordinates equations parameters : Type*}
    [Fintype coordinates] [DecidableEq coordinates]
    [Fintype equations] [Fintype parameters]
    (relator : Matrix equations coordinates R)
    (parametrize : Matrix coordinates parameters R)
    (extract : Matrix parameters coordinates R)
    (correct : Matrix coordinates equations R)
    (hcertificate :
      parametrize * extract + correct * relator = 1)
    (x : coordinates → V) (hx : matrixApply relator x = 0) :
    ∃ a : parameters → V, x = matrixApply parametrize a := by
  refine ⟨matrixApply extract x, ?_⟩
  calc
    x = matrixApply (1 : Matrix coordinates coordinates R) x :=
      (matrixApply_one x).symm
    _ = matrixApply
        (parametrize * extract + correct * relator) x := by
      rw [hcertificate]
    _ = matrixApply (parametrize * extract) x +
        matrixApply (correct * relator) x :=
      matrixApply_add _ _ _
    _ = matrixApply parametrize (matrixApply extract x) +
        matrixApply correct (matrixApply relator x) := by
      rw [matrixApply_mul, matrixApply_mul]
    _ = matrixApply parametrize (matrixApply extract x) := by
      rw [hx]
      have hzero : matrixApply correct (0 : equations → V) = 0 := by
        funext i
        simp [matrixApply]
      rw [hzero, add_zero]

/-- The three distinguished generators, numbered `x`, `y`, and `z`. -/
abbrev Generator := Fin 3

/-- A cocycle coordinate consists of a generator and a point of the finite
permutation action. -/
abbrev Coordinate (n : ℕ) := Generator × Fin n

/-- Flatten a cocycle coordinate.  This is used only to write compact
explicit matrix certificates. -/
def coordinateIndex (n : ℕ) (i : Coordinate n) : ℕ :=
  i.1.val * n + i.2.val

/-- A letter is a generator or its inverse. -/
structure Letter where
  generator : Generator
  inverse : Bool
deriving DecidableEq, Repr

def positive (g : Generator) : Letter := ⟨g, false⟩

def negative (g : Generator) : Letter := ⟨g, true⟩

/-- Select one of the three permutations. -/
def generatorPermutation {n : ℕ}
    (x y z : Equiv.Perm (Fin n)) : Generator → Equiv.Perm (Fin n) :=
  ![x, y, z]

/-- The action of one signed letter. -/
def letterAction {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (l : Letter) (i : Fin n) : Fin n :=
  if l.inverse then (permutation l.generator)⁻¹ i
  else permutation l.generator i

/-- Words are written in multiplication order.  Thus the tail acts first
on a point. -/
def wordAction {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n)) :
    List Letter → Fin n → Fin n
  | [], i => i
  | l :: w, i => letterAction permutation l (wordAction permutation w i)

/-- The contribution of one signed letter to an additive cocycle. -/
def letterCocycle {n : ℕ} {V : Type v} [AddCommGroup V]
    (permutation : Generator → Equiv.Perm (Fin n))
    (c : Coordinate n → V) (l : Letter) (i : Fin n) : V :=
  if l.inverse then
    -c (l.generator, (permutation l.generator)⁻¹ i)
  else c (l.generator, i)

/-- Formal cocycle evaluation of a word. -/
def wordCocycle {n : ℕ} {V : Type v} [AddCommGroup V]
    (permutation : Generator → Equiv.Perm (Fin n))
    (c : Coordinate n → V) : List Letter → Fin n → V
  | [], _ => 0
  | l :: w, i =>
      letterCocycle permutation c l (wordAction permutation w i) +
        wordCocycle permutation c w i

/-- Coefficient of a coordinate in one signed letter. -/
def letterCoefficient {R : Type u} [CommRing R] {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (l : Letter) (i : Fin n) (j : Coordinate n) : R :=
  if l.inverse then
    if j = (l.generator, (permutation l.generator)⁻¹ i) then -1 else 0
  else if j = (l.generator, i) then 1 else 0

/-- Coefficient of a coordinate in the formal cocycle evaluation of a
word. -/
def wordCoefficient {R : Type u} [CommRing R] {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n)) :
    List Letter → Fin n → Coordinate n → R
  | [], _, _ => 0
  | l :: w, i, j =>
      letterCoefficient permutation l (wordAction permutation w i) j +
        wordCoefficient permutation w i j

theorem letterCocycle_eq_sum {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (permutation : Generator → Equiv.Perm (Fin n))
    (c : Coordinate n → V) (l : Letter) (i : Fin n) :
    letterCocycle permutation c l i =
      ∑ j, letterCoefficient (R := R) permutation l i j • c j := by
  classical
  by_cases h : l.inverse
  · simp [letterCocycle, letterCoefficient, h]
  · simp [letterCocycle, letterCoefficient, h]

theorem wordCocycle_eq_sum {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (permutation : Generator → Equiv.Perm (Fin n))
    (c : Coordinate n → V) (w : List Letter) (i : Fin n) :
    wordCocycle permutation c w i =
      ∑ j, wordCoefficient (R := R) permutation w i j • c j := by
  induction w with
  | nil => simp [wordCocycle, wordCoefficient]
  | cons l w ih =>
      rw [wordCocycle]
      rw [letterCocycle_eq_sum (R := R)]
      rw [ih]
      simp only [wordCoefficient, add_smul, Finset.sum_add_distrib]

/-- The six words in the Bianchi presentation. -/
def relatorWord : Fin 6 → List Letter := ![
  [positive 0, positive 0, positive 0],
  [positive 1, positive 1],
  [positive 2, positive 2],
  [positive 1, negative 0, positive 1, negative 0,
    positive 1, negative 0],
  [positive 2, negative 0, positive 2, negative 0,
    positive 2, negative 0],
  [positive 1, positive 2, positive 1, positive 2,
    positive 1, positive 2]]

/-- Interpret a signed letter in a group. -/
def evaluateLetter {G : Type u} [Group G]
    (generator : Generator → G) (l : Letter) : G :=
  if l.inverse then (generator l.generator)⁻¹
  else generator l.generator

/-- Interpret a word in multiplication order. -/
def evaluateWord {G : Type u} [Group G]
    (generator : Generator → G) : List Letter → G
  | [] => 1
  | l :: w => evaluateLetter generator l * evaluateWord generator w

theorem evaluate_relatorWord_of_satisfiesRelators
    {G : Type u} [Group G] (generator : Generator → G)
    (hrel : AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators
      (generator 0) (generator 1) (generator 2)) :
    ∀ r : Fin 6, evaluateWord generator (relatorWord r) = 1 := by
  intro r
  fin_cases r
  · convert hrel.1 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, pow_succ] <;>
      group
  · convert hrel.2.1 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, pow_succ] <;>
      group
  · convert hrel.2.2.1 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, pow_succ] <;>
      group
  · convert hrel.2.2.2.1 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, negative,
        pow_succ] <;>
      group
  · convert hrel.2.2.2.2.1 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, negative,
        pow_succ] <;>
      group
  · convert hrel.2.2.2.2.2 using 1 <;>
      simp [relatorWord, evaluateWord, evaluateLetter, positive, pow_succ] <;>
      group

/-- Coordinate action of an interpreted word. -/
theorem evaluateWord_action
    {G : Type u} [Group G] {n : ℕ}
    (ψ : G →* Equiv.Perm (Fin n))
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hgenerator : ∀ g, ψ (generator g) = permutation g) :
    ∀ (w : List Letter) (i : Fin n),
      ψ (evaluateWord generator w) i = wordAction permutation w i := by
  intro w
  induction w with
  | nil => intro i; simp [evaluateWord, wordAction]
  | cons l w ih =>
      intro i
      rw [evaluateWord, map_mul]
      change ψ (evaluateLetter generator l) (ψ (evaluateWord generator w) i) = _
      rw [ih]
      by_cases h : l.inverse
      · simp [evaluateLetter, letterAction, wordAction, h, hgenerator]
      · simp [evaluateLetter, letterAction, wordAction, h, hgenerator]

/-- Formal word evaluation agrees with every additive cocycle. -/
theorem additiveCocycle_evaluateWord
    {G : Type u} [Group G] {n : ℕ} {V : Type v} [AddCommGroup V]
    (ψ : G →* Equiv.Perm (Fin n))
    (C : G → Fin n → V)
    (hCmul : ∀ g h i, C (g * h) i = C g (ψ h i) + C h i)
    (hCinv : ∀ g i, C g⁻¹ i = -C g (ψ g⁻¹ i))
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hgenerator : ∀ g, ψ (generator g) = permutation g) :
    ∀ (w : List Letter) (i : Fin n),
      C (evaluateWord generator w) i =
        wordCocycle permutation (fun j ↦ C (generator j.1) j.2) w i := by
  intro w
  induction w with
  | nil =>
      intro i
      have hCone : C 1 i = 0 := by
        have h := hCmul 1 1 i
        simpa using h
      simpa [evaluateWord, wordCocycle] using hCone
  | cons l w ih =>
      intro i
      rw [evaluateWord, hCmul, ih]
      rw [evaluateWord_action ψ generator permutation hgenerator]
      by_cases h : l.inverse
      · rw [show evaluateLetter generator l = (generator l.generator)⁻¹ by
          simp [evaluateLetter, h]]
        rw [hCinv]
        have hψ : ψ (generator l.generator)⁻¹ =
            (permutation l.generator)⁻¹ := by
          rw [map_inv, hgenerator]
        simp only [hψ]
        simp [wordCocycle, letterCocycle, h]
      · rw [show evaluateLetter generator l = generator l.generator by
          simp [evaluateLetter, h]]
        simp [wordCocycle, letterCocycle, h]

/-- Matrix of all six relator cocycle equations, one equation at every
point of the permutation action. -/
def relatorMatrix (p : ℕ) {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n)) :
    Matrix (Fin 6 × Fin n) (Coordinate n) (ZMod p) :=
  fun r j ↦ wordCoefficient permutation (relatorWord r.1) r.2 j

theorem matrixApply_relatorMatrix {p n : ℕ}
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (permutation : Generator → Equiv.Perm (Fin n))
    (c : Coordinate n → V) :
    matrixApply (relatorMatrix p permutation) c =
      fun r ↦ wordCocycle permutation c (relatorWord r.1) r.2 := by
  funext r
  exact (wordCocycle_eq_sum (R := ZMod p)
    permutation c (relatorWord r.1) r.2).symm

/-- The actual Schreier cocycle satisfies the reflected linear system. -/
theorem schreierCocycle_relatorMatrix_eq_zero
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] {p n : ℕ} [Module (ZMod p) (Additive A)]
    (o : T) (φ : T ≃ Fin n)
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr (MulAction.toPermHom G T (generator g)) = permutation g)
    (hrel : AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators
      (generator 0) (generator 1) (generator 2))
    (q : MulAction.stabilizer G o →* A) :
    matrixApply (relatorMatrix p permutation)
      (fun j ↦ Additive.ofMul
        (q (Section7SchreierCocycle.schreierCocycle
          o (generator j.1) (φ.symm j.2)))) = 0 := by
  let ψ : G →* Equiv.Perm (Fin n) :=
    φ.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G T)
  let C : G → Fin n → Additive A := fun g i ↦
    Additive.ofMul
      (q (Section7SchreierCocycle.schreierCocycle o g (φ.symm i)))
  have hact (g : G) (i : Fin n) :
      φ.symm (ψ g i) = g • φ.symm i := by
    apply φ.injective
    simp [ψ, Equiv.permCongr_apply]
  have hCmul : ∀ g h i, C (g * h) i = C g (ψ h i) + C h i := by
    intro g h i
    dsimp only [C]
    rw [hact]
    rw [Section7SchreierCocycle.schreierCocycle_mul, map_mul]
    rfl
  have hCinv : ∀ g i, C g⁻¹ i = -C g (ψ g⁻¹ i) := by
    intro g i
    dsimp only [C]
    rw [hact]
    rw [Section7SchreierCocycle.schreierCocycle_inv, map_inv]
    rfl
  have hψ : ∀ g, ψ (generator g) = permutation g := by
    intro g
    exact hpermutation g
  rw [matrixApply_relatorMatrix]
  funext r
  have hword := additiveCocycle_evaluateWord ψ C hCmul hCinv
    generator permutation hψ (relatorWord r.1) r.2
  rw [← hword]
  rw [evaluate_relatorWord_of_satisfiesRelators generator hrel r.1]
  simp [C]

/-- A reflected decomposition makes the whole commutative stabilizer image
cyclic, generated by the residual parameter. -/
theorem schreier_range_le_zpowers_of_decomposition
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] {p n : ℕ} [Module (ZMod p) (Additive A)]
    (o : T) (φ : T ≃ Fin n)
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr (MulAction.toPermHom G T (generator g)) = permutation g)
    (hgenerator : Subgroup.closure (Set.range generator) = ⊤)
    (q : MulAction.stabilizer G o →* A)
    (residual : Coordinate n → ZMod p)
    (b : Fin n → Additive A) (r : Additive A)
    (hdecompose : ∀ g i,
      Additive.ofMul
          (q (Section7SchreierCocycle.schreierCocycle
            o (generator g) (φ.symm i))) =
        b (permutation g i) - b i + residual (g, i) • r) :
    MonoidHom.range q ≤ Subgroup.zpowers r.toMul := by
  let bm : T → A := fun a ↦ (b (φ a)).toMul
  apply range_le_of_generator_cocycle_mod_subgroup
    o (Set.range generator) hgenerator q (Subgroup.zpowers r.toMul) bm
  intro g hg a
  rcases hg with ⟨j, rfl⟩
  have hcoord : φ (generator j • a) = permutation j (φ a) := by
    have h := DFunLike.congr_fun (hpermutation j) (φ a)
    simpa [Equiv.permCongr_apply] using h
  have hres : Additive.toMul (residual (j, φ a) • r) ∈
      Subgroup.zpowers r.toMul :=
    toMul_smul_mem_zpowers r (residual (j, φ a))
  have heq :
      q (Section7SchreierCocycle.schreierCocycle
          o (generator j) a) *
          (bm (generator j • a) * (bm a)⁻¹)⁻¹ =
        Additive.toMul (residual (j, φ a) • r) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_toMul]
    dsimp only [bm]
    simp only [ofMul_toMul]
    have h := hdecompose j (φ a)
    simp only [φ.symm_apply_apply] at h
    rw [h]
    rw [hcoord]
    abel
  rw [heq]
  exact hres

/-- Parameters consist of an arbitrary potential on the points and one
possible residual cohomology parameter. -/
abbrev Parameter (n : ℕ) := Option (Fin n)

def parameterIndex (n : ℕ) : Parameter n → ℕ
  | none => n
  | some i => i.val

def equationIndex (n : ℕ) (i : Fin 6 × Fin n) : ℕ :=
  i.1.val * n + i.2.val

def delta {R : Type u} [CommRing R] {α : Type*} [DecidableEq α]
    (i j : α) : R := if i = j then 1 else 0

/-- Matrix whose `some j` columns are the elementary coboundaries and whose
`none` column is a supplied residual cocycle vector. -/
def coboundaryResidualMatrix {R : Type u} [CommRing R] {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → R) :
    Matrix (Coordinate n) (Parameter n) R
  | (g, i), none => residual (g, i)
  | (g, i), some j =>
      delta j (permutation g i) - delta j i

theorem matrixApply_coboundaryResidualMatrix
    {R : Type u} {V : Type v} [CommRing R]
    [AddCommGroup V] [Module R V] {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → R) (a : Parameter n → V)
    (g : Generator) (i : Fin n) :
    matrixApply (coboundaryResidualMatrix permutation residual) a (g, i) =
      a (some (permutation g i)) - a (some i) +
        residual (g, i) • a none := by
  classical
  simp [matrixApply, coboundaryResidualMatrix, Fintype.sum_option,
    delta, sub_smul, Finset.sum_sub_distrib]
  abel

/-- One entry of the certificate identity, with the two finite index types
written as structured sums.  This is propositionally the usual matrix
product, but its reduction depth is linear in `n + 6` rather than `6 * n`.
That distinction matters for the largest explicit certificates. -/
def certificateEntry (p : ℕ) {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod p)
    (extract : Matrix (Parameter n) (Coordinate n) (ZMod p))
    (correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p))
    (i j : Coordinate n) : ZMod p :=
  (coboundaryResidualMatrix permutation residual i none * extract none j +
      ∑ k : Fin n,
        coboundaryResidualMatrix permutation residual i (some k) *
          extract (some k) j) +
    ∑ r : Fin 6, ∑ k : Fin n,
      correct i (r, k) * relatorMatrix p permutation (r, k) j

/-- The finite certificate consumed by the generic exactness theorem.  Its
entrywise formulation is equivalent to the matrix identity and gives the
kernel evaluator a balanced representation of the equation index. -/
def HasCocycleCertificate (p : ℕ) {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod p) : Prop :=
  ∃ extract : Matrix (Parameter n) (Coordinate n) (ZMod p),
    ∃ correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p),
      ∀ i j, certificateEntry p permutation residual extract correct i j =
        delta i j

theorem certificateMatrix_eq_one {p n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod p)
    (extract : Matrix (Parameter n) (Coordinate n) (ZMod p))
    (correct : Matrix (Coordinate n) (Fin 6 × Fin n) (ZMod p))
    (hcertificate : ∀ i j,
      certificateEntry p permutation residual extract correct i j =
        delta i j) :
    coboundaryResidualMatrix permutation residual * extract +
      correct * relatorMatrix p permutation = 1 := by
  apply Matrix.ext
  intro i j
  simpa only [certificateEntry, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_option, Fintype.sum_prod_type, Matrix.one_apply, delta] using
      hcertificate i j

/-- A cocycle satisfying all reflected relator equations is a coboundary
plus one residual parameter. -/
theorem decompose_of_certificate
    {p n : ℕ} {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod p)
    (hcertificate : HasCocycleCertificate p permutation residual)
    (c : Coordinate n → V)
    (hrelator : matrixApply (relatorMatrix p permutation) c = 0) :
    ∃ b : Fin n → V, ∃ r : V,
      ∀ g i, c (g, i) =
        b (permutation g i) - b i + residual (g, i) • r := by
  rcases hcertificate with ⟨extract, correct, hentries⟩
  have hcorrect :
      coboundaryResidualMatrix permutation residual * extract +
        correct * relatorMatrix p permutation = 1 :=
    certificateMatrix_eq_one permutation residual extract correct hentries
  obtain ⟨a, ha⟩ := exists_parameters_of_certificate
    (relatorMatrix p permutation)
    (coboundaryResidualMatrix permutation residual)
    extract correct hcorrect c hrelator
  refine ⟨fun i ↦ a (some i), a none, ?_⟩
  intro g i
  rw [ha]
  exact matrixApply_coboundaryResidualMatrix
    permutation residual a g i

/-- End-to-end use of a finite row-reduction certificate for one coset
action. -/
theorem schreier_range_le_zpowers_of_certificate
    {G : Type u} {T : Type*} {A : Type v}
    [Group G] [MulAction G T] [MulAction.IsPretransitive G T]
    [CommGroup A] {p n : ℕ} [Module (ZMod p) (Additive A)]
    (o : T) (φ : T ≃ Fin n)
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr (MulAction.toPermHom G T (generator g)) = permutation g)
    (hgenerator : Subgroup.closure (Set.range generator) = ⊤)
    (hrel : AbsoluteProfiniteRigidity.Section7Presentation.SatisfiesRelators
      (generator 0) (generator 1) (generator 2))
    (q : MulAction.stabilizer G o →* A)
    (residual : Coordinate n → ZMod p)
    (hcertificate : HasCocycleCertificate p permutation residual) :
    ∃ r : A, MonoidHom.range q ≤ Subgroup.zpowers r := by
  let c : Coordinate n → Additive A := fun j ↦ Additive.ofMul
    (q (Section7SchreierCocycle.schreierCocycle
      o (generator j.1) (φ.symm j.2)))
  have hc : matrixApply (relatorMatrix p permutation) c = 0 :=
    schreierCocycle_relatorMatrix_eq_zero o φ generator permutation
      hpermutation hrel q
  obtain ⟨b, r, hdecompose⟩ :=
    decompose_of_certificate permutation residual hcertificate c hc
  refine ⟨r.toMul, ?_⟩
  exact schreier_range_le_zpowers_of_decomposition
    o φ generator permutation hpermutation hgenerator q residual
      b r hdecompose

end

end Submission.Section7CocycleLinear
