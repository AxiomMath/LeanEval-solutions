module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCoxeterFibreFaithful

@[expose] public section

/-!
# A faithful Schreier model for the sister holonomy

The finite coset transition table is decorated by elements of the explicit
free-by-cyclic sister group.  Doubling its right action gives a second
representation of the tetrahedral Coxeter group.  Comparing this action
with the faithful integral Tits representation will certify faithfulness
of the concrete sister holonomy.
-/

namespace Submission.Section7SisterHolonomyFaithful

open Submission.SisterBundleMappingTorus

noncomputable section

abbrev tetrahedralCoxeterMatrix : CoxeterMatrix (Fin 4) :=
  Submission.Section7SisterCoxeterFibreFaithful.tetrahedralCoxeterMatrix

inductive L | t | ti | c | ci

open L

def C : CyclicCoverGroup 1 := SemidirectProduct.inl fibreGeneratorA
def T : CyclicCoverGroup 1 :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

def ev : List L → CyclicCoverGroup 1
  | [] => 1
  | t :: w => T * ev w
  | ti :: w => T⁻¹ * ev w
  | c :: w => C * ev w
  | ci :: w => C⁻¹ * ev w

def A : FibreGroup := fibreGeneratorA
def B : FibreGroup := fibreGeneratorB

def E (w : FibreGroup) (n : ℤ) : CyclicCoverGroup 1 :=
  ⟨w, Multiplicative.ofAdd n⟩

@[simp] theorem E_mul (u v : FibreGroup) (m n : ℤ) :
    E u m * E v n = E (u * (sisterMonodromyAut ^ m) v) (m + n) := by
  apply SemidirectProduct.ext
  · simp [E, zpowersHom_apply]
  · simp [E]

@[simp] theorem E_inv (u : FibreGroup) (m : ℤ) :
    (E u m)⁻¹ = E ((sisterMonodromyAut ^ (-m)) u⁻¹) (-m) := by
  apply SemidirectProduct.ext
  · simp [E, zpowersHom_apply]
  · simp [E]

@[simp] theorem E_one : E 1 0 = 1 := rfl

@[simp] theorem monodromy_A :
    sisterMonodromyAut A = A ^ (-3 : ℤ) * B⁻¹ := by
  simp [sisterMonodromyAut, sisterMonodromyHom, A, B,
    fibreGeneratorA, fibreGeneratorB]

@[simp] theorem monodromy_B : sisterMonodromyAut B = A := by
  simp [sisterMonodromyAut, sisterMonodromyHom, A, B,
    fibreGeneratorA, fibreGeneratorB]

@[simp] theorem monodromy_inv_A :
    sisterMonodromyAut⁻¹ A = B := by
  simp [sisterMonodromyAut, sisterMonodromyInverseHom, A, B,
    fibreGeneratorA, fibreGeneratorB]

@[simp] theorem monodromy_symm_A :
    sisterMonodromyAut.symm A = B := monodromy_inv_A

@[simp] theorem monodromy_inv_B :
    sisterMonodromyAut⁻¹ B = A⁻¹ * B ^ (-3 : ℤ) := by
  simp [sisterMonodromyAut, sisterMonodromyInverseHom, A, B,
    fibreGeneratorA, fibreGeneratorB]

@[simp] theorem monodromy_symm_B :
    sisterMonodromyAut.symm B = A⁻¹ * B ^ (-3 : ℤ) := monodromy_inv_B

def outputX : Fin 12 → CyclicCoverGroup 1 :=
  ![
    E (A⁻¹ * A⁻¹ * B⁻¹ * A * B * A * A) 0,
    E 1 0,
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B * A * A) 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) 1,
    E 1 0,
    E 1 0,
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B * A * A) 0,
    E 1 0,
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) (-1)
  ]

def nextX : Fin 12 → Fin 12 :=
  ![3, 6, 1, 5, 11, 0, 2, 10, 4, 7, 9, 8]

def previousX : Fin 12 → Fin 12 :=
  ![5, 2, 6, 0, 8, 3, 1, 9, 11, 10, 7, 4]

def outputY : Fin 12 → CyclicCoverGroup 1 :=
  ![
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) (-1),
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) (-1),
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ *
      A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) 1,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) (-1),
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ *
      A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) 1,
    E (B * A * A) 0,
    E (A⁻¹ * A⁻¹ * B⁻¹) 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ *
      A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) 1,
    E 1 0
  ]

def nextY : Fin 12 → Fin 12 :=
  ![2, 7, 0, 4, 3, 10, 11, 1, 9, 8, 5, 6]

def outputZ : Fin 12 → CyclicCoverGroup 1 :=
  ![
    E 1 0,
    E 1 0,
    E 1 0,
    E 1 0,
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A * B * A * A) 0,
    E 1 0,
    E 1 0,
    E 1 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B * A * A) 0,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) 1,
    E (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) (-1)
  ]

def nextZ : Fin 12 → Fin 12 :=
  ![4, 3, 7, 1, 0, 9, 8, 2, 6, 5, 11, 10]

abbrev SchreierState := Fin 12 × CyclicCoverGroup 1

def rightPerm (next previous : Fin 12 → Fin 12)
    (output : Fin 12 → CyclicCoverGroup 1)
    (hpn : ∀ i, previous (next i) = i)
    (hnp : ∀ i, next (previous i) = i) : Equiv.Perm SchreierState where
  toFun q := (next q.1, q.2 * output q.1)
  invFun q := (previous q.1, q.2 * (output (previous q.1))⁻¹)
  left_inv q := by
    rcases q with ⟨i, g⟩
    apply Prod.ext
    · exact hpn i
    · dsimp
      rw [hpn]
      group
  right_inv q := by
    rcases q with ⟨i, g⟩
    apply Prod.ext
    · exact hnp i
    · dsimp
      group

def rightX : Equiv.Perm SchreierState :=
  rightPerm nextX previousX outputX
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)

def rightY : Equiv.Perm SchreierState :=
  rightPerm nextY nextY outputY
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)

def rightZ : Equiv.Perm SchreierState :=
  rightPerm nextZ nextZ outputZ
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)

def permX : Equiv.Perm SchreierState := rightX⁻¹
def permY : Equiv.Perm SchreierState := rightY⁻¹
def permZ : Equiv.Perm SchreierState := rightZ⁻¹

@[simp] theorem rightX_apply (i : Fin 12) (g : CyclicCoverGroup 1) :
    rightX (i, g) = (nextX i, g * outputX i) := rfl

@[simp] theorem permX_apply (i : Fin 12) (g : CyclicCoverGroup 1) :
    permX (i, g) =
      (previousX i, g * (outputX (previousX i))⁻¹) := rfl

theorem outputX_cycle (i : Fin 12) :
    outputX i * outputX (nextX i) * outputX (nextX (nextX i)) = 1 := by
  fin_cases i <;>
    simp [outputX, nextX, monodromy_A, monodromy_B,
      monodromy_inv_A, monodromy_inv_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem nextX_cycle (i : Fin 12) :
    nextX (nextX (nextX i)) = i := by
  fin_cases i <;> rfl

theorem rightX_pow_three : rightX ^ 3 = 1 := by
  apply Equiv.ext
  rintro ⟨i, g⟩
  change rightX (rightX (rightX (i, g))) = (i, g)
  simp only [rightX_apply]
  apply Prod.ext
  · exact nextX_cycle i
  · dsimp
    calc
      g * outputX i * outputX (nextX i) *
          outputX (nextX (nextX i)) =
          g * (outputX i * outputX (nextX i) *
            outputX (nextX (nextX i))) := by group
      _ = g := by rw [outputX_cycle, mul_one]

theorem permX_pow_three : permX ^ 3 = 1 := by
  rw [permX, inv_pow, rightX_pow_three, inv_one]

inductive RL | x | y | z

open RL

def rlNext : RL → Fin 12 → Fin 12
  | x => nextX
  | y => nextY
  | z => nextZ

def rlOutput : RL → Fin 12 → CyclicCoverGroup 1
  | x => outputX
  | y => outputY
  | z => outputZ

def rlPerm : RL → Equiv.Perm SchreierState
  | x => rightX
  | y => rightY
  | z => rightZ

def walkState : List RL → Fin 12 → Fin 12
  | [], i => i
  | l :: w, i => walkState w (rlNext l i)

def walkOutput : List RL → Fin 12 → CyclicCoverGroup 1
  | [], _ => 1
  | l :: w, i => rlOutput l i * walkOutput w (rlNext l i)

def forwardPerm : List RL → Equiv.Perm SchreierState
  | [] => 1
  | l :: w => forwardPerm w * rlPerm l

theorem forwardPerm_apply (w : List RL) (i : Fin 12)
    (g : CyclicCoverGroup 1) :
    forwardPerm w (i, g) =
      (walkState w i, g * walkOutput w i) := by
  induction w generalizing i g with
  | nil => simp [forwardPerm, walkState, walkOutput]
  | cons l w ih =>
      simp only [forwardPerm, Equiv.Perm.mul_apply]
      rw [show rlPerm l (i, g) =
          (rlNext l i, g * rlOutput l i) by cases l <;> rfl,
        ih]
      apply Prod.ext
      · rfl
      · simp only [walkOutput, walkState]
        group

theorem forwardPerm_eq_one_of_certificate (w : List RL)
    (hs : ∀ i, walkState w i = i)
    (ho : ∀ i, walkOutput w i = 1) : forwardPerm w = 1 := by
  apply Equiv.ext
  rintro ⟨i, g⟩
  rw [forwardPerm_apply, hs, ho]
  simp

theorem walk_yx_state (i : Fin 12) :
    walkState [y, x, y, x, y, x] i = i := by
  fin_cases i <;> rfl

theorem walk_yy_state (i : Fin 12) :
    walkState [y, y] i = i := by
  fin_cases i <;> rfl

theorem walk_yy_output (i : Fin 12) :
    walkOutput [y, y] i = 1 := by
  fin_cases i <;>
    simp [walkOutput, rlNext, rlOutput, nextY, outputY,
      monodromy_A, monodromy_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem walk_zz_state (i : Fin 12) :
    walkState [z, z] i = i := by
  fin_cases i <;> rfl

theorem walk_zz_output (i : Fin 12) :
    walkOutput [z, z] i = 1 := by
  fin_cases i <;>
    simp [walkOutput, rlNext, rlOutput, nextZ, outputZ,
      monodromy_A, monodromy_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem walk_yx_output (i : Fin 12) :
    walkOutput [y, x, y, x, y, x] i = 1 := by
  fin_cases i <;>
    simp [walkOutput, rlNext, rlOutput, nextX, nextY, outputX, outputY,
      monodromy_A, monodromy_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem walk_zx_state (i : Fin 12) :
    walkState [z, x, z, x, z, x] i = i := by
  fin_cases i <;> rfl

theorem walk_zx_output (i : Fin 12) :
    walkOutput [z, x, z, x, z, x] i = 1 := by
  fin_cases i <;>
    simp [walkOutput, rlNext, rlOutput, nextX, nextZ, outputX, outputZ,
      monodromy_A, monodromy_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem walk_yz_state (i : Fin 12) :
    walkState [y, z, y, z, y, z] i = i := by
  fin_cases i <;> rfl

theorem walk_yz_output (i : Fin 12) :
    walkOutput [y, z, y, z, y, z] i = 1 := by
  fin_cases i <;>
    simp [walkOutput, rlNext, rlOutput, nextY, nextZ, outputY, outputZ,
      monodromy_A, monodromy_B, monodromy_symm_A,
      monodromy_symm_B] <;>
    group <;>
    simp [E]

theorem rightX_mul_rightY_pow_three : (rightX * rightY) ^ 3 = 1 := by
  have h := forwardPerm_eq_one_of_certificate
    [y, x, y, x, y, x] walk_yx_state walk_yx_output
  calc
    (rightX * rightY) ^ 3 = forwardPerm [y, x, y, x, y, x] := by
      simp [forwardPerm, rlPerm, pow_succ, mul_assoc]
    _ = 1 := h

theorem rightY_pow_two : rightY ^ 2 = 1 := by
  have h := forwardPerm_eq_one_of_certificate
    [y, y] walk_yy_state walk_yy_output
  simpa [forwardPerm, rlPerm, pow_two] using h

theorem rightZ_pow_two : rightZ ^ 2 = 1 := by
  have h := forwardPerm_eq_one_of_certificate
    [z, z] walk_zz_state walk_zz_output
  simpa [forwardPerm, rlPerm, pow_two] using h

theorem rightX_mul_rightZ_pow_three : (rightX * rightZ) ^ 3 = 1 := by
  have h := forwardPerm_eq_one_of_certificate
    [z, x, z, x, z, x] walk_zx_state walk_zx_output
  calc
    (rightX * rightZ) ^ 3 = forwardPerm [z, x, z, x, z, x] := by
      simp [forwardPerm, rlPerm, pow_succ, mul_assoc]
    _ = 1 := h

theorem rightZ_mul_rightY_pow_three : (rightZ * rightY) ^ 3 = 1 := by
  have h := forwardPerm_eq_one_of_certificate
    [y, z, y, z, y, z] walk_yz_state walk_yz_output
  calc
    (rightZ * rightY) ^ 3 = forwardPerm [y, z, y, z, y, z] := by
      simp [forwardPerm, rlPerm, pow_succ, mul_assoc]
    _ = 1 := h

theorem permY_pow_two : permY ^ 2 = 1 := by
  rw [permY, inv_pow, rightY_pow_two, inv_one]

theorem permZ_pow_two : permZ ^ 2 = 1 := by
  rw [permZ, inv_pow, rightZ_pow_two, inv_one]

theorem permY_inv : permY⁻¹ = permY := by
  apply inv_eq_iff_mul_eq_one.mpr
  simpa [pow_two] using permY_pow_two

theorem permZ_inv : permZ⁻¹ = permZ := by
  apply inv_eq_iff_mul_eq_one.mpr
  simpa [pow_two] using permZ_pow_two

theorem permY_mul_permX_pow_three : (permY * permX) ^ 3 = 1 := by
  rw [show permY * permX = (rightX * rightY)⁻¹ by
    simp only [permX, permY, mul_inv_rev]]
  rw [inv_pow, rightX_mul_rightY_pow_three, inv_one]

theorem permZ_mul_permX_pow_three : (permZ * permX) ^ 3 = 1 := by
  rw [show permZ * permX = (rightX * rightZ)⁻¹ by
    simp only [permX, permZ, mul_inv_rev]]
  rw [inv_pow, rightX_mul_rightZ_pow_three, inv_one]

theorem permY_mul_permZ_pow_three : (permY * permZ) ^ 3 = 1 := by
  rw [show permY * permZ = (rightZ * rightY)⁻¹ by
    simp only [permY, permZ, mul_inv_rev]]
  rw [inv_pow, rightZ_mul_rightY_pow_three, inv_one]

abbrev CoxeterState := Bool × SchreierState

/-- The reflection whose product with the parity reflection is `p`. -/
def doubledReflection (p : Equiv.Perm SchreierState) :
    Equiv.Perm CoxeterState where
  toFun
    | (false, q) => (true, p q)
    | (true, q) => (false, p⁻¹ q)
  invFun
    | (false, q) => (true, p q)
    | (true, q) => (false, p⁻¹ q)
  left_inv q := by
    rcases q with ⟨b, q⟩
    cases b <;> simp
  right_inv q := by
    rcases q with ⟨b, q⟩
    cases b <;> simp

theorem doubled_mul_pow_false (p q : Equiv.Perm SchreierState)
    (n : ℕ) (s : SchreierState) :
    ((doubledReflection p * doubledReflection q) ^ n) (false, s) =
      (false, ((p⁻¹ * q) ^ n) s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      change
        ((doubledReflection p * doubledReflection q) ^ n)
            (false, p⁻¹ (q s)) =
          (false, ((p⁻¹ * q) ^ n) (p⁻¹ (q s)))
      exact ih _

theorem doubled_mul_pow_true (p q : Equiv.Perm SchreierState)
    (n : ℕ) (s : SchreierState) :
    ((doubledReflection p * doubledReflection q) ^ n) (true, s) =
      (true, ((p * q⁻¹) ^ n) s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      change
        ((doubledReflection p * doubledReflection q) ^ n)
            (true, p (q⁻¹ s)) =
          (true, ((p * q⁻¹) ^ n) (p (q⁻¹ s)))
      exact ih _

theorem doubled_mul_pow_eq_one_of
    (p q : Equiv.Perm SchreierState) (n : ℕ)
    (h : (p⁻¹ * q) ^ n = 1) :
    (doubledReflection p * doubledReflection q) ^ n = 1 := by
  have hother : (p * q⁻¹) ^ n = 1 := by
    have hbase : p * q⁻¹ = p * (p⁻¹ * q)⁻¹ * p⁻¹ := by group
    rw [hbase]
    change ((MulAut.conj p) ((p⁻¹ * q)⁻¹)) ^ n = 1
    rw [← map_pow, inv_pow, h]
    simp
  apply Equiv.ext
  rintro ⟨b, s⟩
  cases b
  · rw [doubled_mul_pow_false, h]
    simp
  · rw [doubled_mul_pow_true, hother]
    simp

def schreierSimple : Fin 4 → Equiv.Perm CoxeterState :=
  ![doubledReflection 1, doubledReflection permY,
    doubledReflection permZ, doubledReflection permX]

theorem schreierSimple_relation (i j : Fin 4) :
    (schreierSimple i * schreierSimple j) ^
      tetrahedralCoxeterMatrix i j = 1 := by
  fin_cases i <;> fin_cases j
  · change (doubledReflection 1 * doubledReflection 1) ^ 1 = 1
    apply doubled_mul_pow_eq_one_of
    simp
  · change (doubledReflection 1 * doubledReflection permY) ^ 2 = 1
    apply doubled_mul_pow_eq_one_of
    simpa using permY_pow_two
  · change (doubledReflection 1 * doubledReflection permZ) ^ 2 = 1
    apply doubled_mul_pow_eq_one_of
    simpa using permZ_pow_two
  · change (doubledReflection 1 * doubledReflection permX) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    simpa using permX_pow_three
  · change (doubledReflection permY * doubledReflection 1) ^ 2 = 1
    apply doubled_mul_pow_eq_one_of
    simpa using permY_pow_two
  · change (doubledReflection permY * doubledReflection permY) ^ 1 = 1
    apply doubled_mul_pow_eq_one_of
    simpa [pow_two] using permY_pow_two
  · change (doubledReflection permY * doubledReflection permZ) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [permY_inv]
    exact permY_mul_permZ_pow_three
  · change (doubledReflection permY * doubledReflection permX) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [permY_inv]
    exact permY_mul_permX_pow_three
  · change (doubledReflection permZ * doubledReflection 1) ^ 2 = 1
    apply doubled_mul_pow_eq_one_of
    simpa using permZ_pow_two
  · change (doubledReflection permZ * doubledReflection permY) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [← permY_inv, ← mul_inv_rev, inv_pow,
      permY_mul_permZ_pow_three, inv_one]
  · change (doubledReflection permZ * doubledReflection permZ) ^ 1 = 1
    apply doubled_mul_pow_eq_one_of
    simpa [pow_two] using permZ_pow_two
  · change (doubledReflection permZ * doubledReflection permX) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [permZ_inv]
    exact permZ_mul_permX_pow_three
  · change (doubledReflection permX * doubledReflection 1) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [mul_one, inv_pow, permX_pow_three, inv_one]
  · change (doubledReflection permX * doubledReflection permY) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [show permX⁻¹ * permY = (permY * permX)⁻¹ by
      rw [mul_inv_rev, permY_inv]]
    rw [inv_pow, permY_mul_permX_pow_three, inv_one]
  · change (doubledReflection permX * doubledReflection permZ) ^ 3 = 1
    apply doubled_mul_pow_eq_one_of
    rw [show permX⁻¹ * permZ = (permZ * permX)⁻¹ by
      rw [mul_inv_rev, permZ_inv]]
    rw [inv_pow, permZ_mul_permX_pow_three, inv_one]
  · change (doubledReflection permX * doubledReflection permX) ^ 1 = 1
    apply doubled_mul_pow_eq_one_of
    simp

def x0 : CyclicCoverGroup 1 :=
  ⟨A⁻¹ * A⁻¹ * B⁻¹ * A * B * A * A, 1⟩

def x3 : CyclicCoverGroup 1 :=
  ⟨A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B * A * A, 1⟩

def x4 : CyclicCoverGroup 1 :=
  ⟨A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹,
    Multiplicative.ofAdd 1⟩

def x11 : CyclicCoverGroup 1 :=
  ⟨A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹,
    Multiplicative.ofAdd (-1)⟩

example : x0 * x3 = 1 := by
  apply SemidirectProduct.ext
  · simp [x0, x3]
    group
  · simp [x0, x3]

example : x4 * x11 * x3 = 1 := by
  apply SemidirectProduct.ext
  · change
      (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * A⁻¹ * A⁻¹ * B⁻¹) *
          sisterMonodromyAut
            (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B⁻¹) *
        (A⁻¹ * A⁻¹ * B⁻¹ * A⁻¹ * B * A * A) = 1
    simp [sisterMonodromyAut, sisterMonodromyHom, A, B,
      fibreGeneratorA, fibreGeneratorB]
    group
  · simp [x4, x11, x3]

open Submission.Section7SisterCoxeterFibreFaithful
open Submission.Section7SisterTitsFibreMatrices
open Matrix
open Submission.TetrahedralTitsRoots
open Submission.EisensteinTitsIntertwiner
open Submission.EisensteinHermitianAction
open Submission.BianchiPresentationGenerators
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterHolonomyBianchiWords
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyInjectivityReduction
open Submission.Section7SisterCosetGeneration

/-- The Coxeter representation supplied by the decorated Schreier table. -/
def schreierCoxeterHom : tetrahedralCoxeterMatrix.Group →*
    Equiv.Perm CoxeterState :=
  tetrahedralCoxeterMatrix.toCoxeterSystem.lift
    ⟨schreierSimple, schreierSimple_relation⟩

@[simp] theorem schreierCoxeterHom_simple (i : Fin 4) :
    schreierCoxeterHom (tetrahedralCoxeterMatrix.simple i) =
      schreierSimple i :=
  tetrahedralCoxeterMatrix.toCoxeterSystem.lift_apply_simple
    schreierSimple_relation i

/-- The three standard orientation-preserving Coxeter generators. -/
def coxeterX : tetrahedralCoxeterMatrix.Group :=
  tetrahedralCoxeterMatrix.simple 0 * tetrahedralCoxeterMatrix.simple 3

def coxeterY : tetrahedralCoxeterMatrix.Group :=
  tetrahedralCoxeterMatrix.simple 0 * tetrahedralCoxeterMatrix.simple 1

def coxeterZ : tetrahedralCoxeterMatrix.Group :=
  tetrahedralCoxeterMatrix.simple 0 * tetrahedralCoxeterMatrix.simple 2

/-- Coxeter words for the two concrete holonomy generators. -/
def coxeterC : tetrahedralCoxeterMatrix.Group :=
  coxeterX⁻¹ * coxeterY * coxeterZ * coxeterY * coxeterX⁻¹ *
    coxeterZ * coxeterY * coxeterX * coxeterZ * coxeterY * coxeterX

def coxeterT : tetrahedralCoxeterMatrix.Group :=
  coxeterX⁻¹ * coxeterZ * coxeterY * coxeterX⁻¹ * coxeterZ *
    coxeterY * coxeterX * coxeterZ * coxeterX⁻¹ * coxeterY *
    coxeterZ * coxeterX

def coxeterB : tetrahedralCoxeterMatrix.Group :=
  coxeterT⁻¹ * coxeterC * coxeterT

@[simp] theorem schreierCoxeterHom_coxeterX_false (s : SchreierState) :
    schreierCoxeterHom coxeterX (false, s) = (false, permX s) := by
  rfl

@[simp] theorem schreierCoxeterHom_coxeterX_inv_false (s : SchreierState) :
    schreierCoxeterHom coxeterX⁻¹ (false, s) = (false, rightX s) := by
  rfl

@[simp] theorem schreierCoxeterHom_coxeterX_symm_false (s : SchreierState) :
    (schreierCoxeterHom coxeterX)⁻¹ (false, s) =
      (false, rightX s) := by
  rfl

@[simp] theorem schreierCoxeterHom_coxeterX_equivSymm_false
    (s : SchreierState) :
    Equiv.symm (schreierCoxeterHom coxeterX) (false, s) =
      (false, rightX s) := by
  rfl

@[simp] theorem schreierCoxeterHom_coxeterY_false (s : SchreierState) :
    schreierCoxeterHom coxeterY (false, s) = (false, permY s) := by
  rfl

@[simp] theorem schreierCoxeterHom_coxeterZ_false (s : SchreierState) :
    schreierCoxeterHom coxeterZ (false, s) = (false, permZ s) := by
  rfl

/-- At the identity Schreier representative, the Coxeter `C` word is right
translation by the inverse of the first free-fibre generator. -/
theorem schreierCoxeterHom_coxeterC_base
    (g : CyclicCoverGroup 1) :
    schreierCoxeterHom coxeterC (false, (2, g)) =
      (false, (2, g * C⁻¹)) := by
  simp [coxeterC, permX, permY, permZ, rightX, rightY, rightZ,
    rightPerm, nextX, previousX, outputX, nextY, outputY,
    nextZ, outputZ, C,
    schreierCoxeterHom_coxeterX_equivSymm_false]
  apply_fun (fun x => g⁻¹ * x)
  · simp only [← mul_assoc, inv_mul_cancel, one_mul]
    simp only [E_mul]
    apply SemidirectProduct.ext
    · dsimp only [E]
      simp [monodromy_symm_A, monodromy_symm_B]
      change _ = A⁻¹
      group
    · change (1 : Multiplicative ℤ) = 1
      rfl
  · intro x y h
    exact mul_left_cancel h

/-- At the identity Schreier representative, the Coxeter `T` word is right
translation by the inverse stable letter. -/
theorem schreierCoxeterHom_coxeterT_base
    (g : CyclicCoverGroup 1) :
    schreierCoxeterHom coxeterT (false, (2, g)) =
      (false, (2, g * T⁻¹)) := by
  simp [coxeterT, permX, permY, permZ, rightX, rightY, rightZ,
    rightPerm, nextX, previousX, outputX, nextY, outputY,
    nextZ, outputZ, T,
    schreierCoxeterHom_coxeterX_equivSymm_false]
  apply_fun (fun x => g⁻¹ * x)
  · simp only [← mul_assoc, inv_mul_cancel, one_mul]
    simp only [E_mul]
    apply SemidirectProduct.ext
    · dsimp only [E]
      simp [monodromy_symm_A, monodromy_symm_B]
      group
    · change (Multiplicative.ofAdd (-1 : ℤ)) = _
      simp
  · intro x y h
    exact mul_left_cancel h

/-- The inverse Coxeter `T` word acts by the forward stable-letter right
translation at the base Schreier state. -/
theorem schreierCoxeterHom_coxeterT_inv_base
    (g : CyclicCoverGroup 1) :
    schreierCoxeterHom coxeterT⁻¹ (false, (2, g)) =
      (false, (2, g * T)) := by
  rw [map_inv]
  change Equiv.symm (schreierCoxeterHom coxeterT)
    (false, (2, g)) = (false, (2, g * T))
  apply (schreierCoxeterHom coxeterT).injective
  rw [Equiv.apply_symm_apply]
  rw [schreierCoxeterHom_coxeterT_base]
  congr 3
  group

theorem schreierCoxeterHom_coxeterT_equivSymm_base
    (g : CyclicCoverGroup 1) :
    Equiv.symm (schreierCoxeterHom coxeterT) (false, (2, g)) =
      (false, (2, g * T)) := by
  apply (schreierCoxeterHom coxeterT).injective
  rw [Equiv.apply_symm_apply]
  rw [schreierCoxeterHom_coxeterT_base]
  congr 3
  group

/-- The eliminated second fibre generator is `T⁻¹ C T` in the explicit
free-by-cyclic group. -/
theorem T_inv_mul_C_mul_T_eq_inl_B :
    T⁻¹ * C * T = SemidirectProduct.inl B := by
  apply SemidirectProduct.ext
  · simp [T, C, zpowersHom_apply]
    change sisterMonodromyAut.symm A = B
    exact monodromy_symm_A
  · simp [T, C]

/-- The Coxeter word for the second free-fibre generator acts by right
translation by that generator's inverse. -/
theorem schreierCoxeterHom_coxeterB_base
    (g : CyclicCoverGroup 1) :
    schreierCoxeterHom coxeterB (false, (2, g)) =
      (false, (2, g * (SemidirectProduct.inl B)⁻¹)) := by
  rw [coxeterB, map_mul, map_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply]
  rw [schreierCoxeterHom_coxeterT_base,
    schreierCoxeterHom_coxeterC_base,
    schreierCoxeterHom_coxeterT_inv_base]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · rw [← T_inv_mul_C_mul_T_eq_inl_B]
      group

/-- Map the two free-fibre generators to the Coxeter words `C` and `B`. -/
def fibreToCoxeter : FibreGroup →* tetrahedralCoxeterMatrix.Group :=
  FreeGroup.lift ![coxeterC, coxeterB]

@[simp] theorem fibreToCoxeter_generatorA :
    fibreToCoxeter fibreGeneratorA = coxeterC := by
  simp [fibreToCoxeter, fibreGeneratorA]

@[simp] theorem fibreToCoxeter_generatorB :
    fibreToCoxeter fibreGeneratorB = coxeterB := by
  simp [fibreToCoxeter, fibreGeneratorB]

theorem schreierCoxeterHom_fibreGenerator_base
    (i : Fin 2) (g : CyclicCoverGroup 1) :
    schreierCoxeterHom (fibreToCoxeter (FreeGroup.of i))
        (false, (2, g)) =
      (false, (2,
        g * (SemidirectProduct.inl (FreeGroup.of i))⁻¹)) := by
  fin_cases i
  · change schreierCoxeterHom (fibreToCoxeter fibreGeneratorA)
        (false, (2, g)) =
      (false, (2, g * (SemidirectProduct.inl fibreGeneratorA)⁻¹))
    rw [fibreToCoxeter_generatorA]
    simpa only [C] using schreierCoxeterHom_coxeterC_base g
  · change schreierCoxeterHom (fibreToCoxeter fibreGeneratorB)
        (false, (2, g)) =
      (false, (2, g * (SemidirectProduct.inl fibreGeneratorB)⁻¹))
    rw [fibreToCoxeter_generatorB]
    exact schreierCoxeterHom_coxeterB_base g

theorem schreierCoxeterHom_fibreGenerator_inv_base
    (i : Fin 2) (g : CyclicCoverGroup 1) :
    schreierCoxeterHom (fibreToCoxeter (FreeGroup.of i)⁻¹)
        (false, (2, g)) =
      (false, (2,
        g * (SemidirectProduct.inl (FreeGroup.of i)⁻¹)⁻¹)) := by
  rw [map_inv, map_inv]
  change Equiv.symm
      (schreierCoxeterHom (fibreToCoxeter (FreeGroup.of i)))
        (false, (2, g)) =
    (false, (2,
      g * (SemidirectProduct.inl (FreeGroup.of i)⁻¹)⁻¹))
  apply (schreierCoxeterHom
    (fibreToCoxeter (FreeGroup.of i))).injective
  rw [Equiv.apply_symm_apply]
  rw [schreierCoxeterHom_fibreGenerator_base]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · simp only [map_inv]
      group

/-- The Schreier action of an arbitrary fibre word is inverse right
translation by its canonical inclusion in the cyclic cover. -/
theorem schreierCoxeterHom_fibreToCoxeter_base
    (u : FibreGroup) (g : CyclicCoverGroup 1) :
    schreierCoxeterHom (fibreToCoxeter u) (false, (2, g)) =
      (false, (2, g * (SemidirectProduct.inl u)⁻¹)) := by
  refine FreeGroup.induction_on
    (motive := fun u : FibreGroup => ∀ g : CyclicCoverGroup 1,
      schreierCoxeterHom (fibreToCoxeter u) (false, (2, g)) =
        (false, (2, g * (SemidirectProduct.inl u)⁻¹)))
    u ?_ ?_ ?_ ?_ g
  · intro g
    simp
  · intro i g
    exact schreierCoxeterHom_fibreGenerator_base i g
  · intro i _hi g
    exact schreierCoxeterHom_fibreGenerator_inv_base i g
  · intro a b ha hb g
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · simp only [map_mul, map_inv]
        group

/-- The two fibre Coxeter words freely generate: the decorated Schreier
action recovers every input word by evaluating at its identity state. -/
theorem fibreToCoxeter_injective : Function.Injective fibreToCoxeter := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro u hu
    rw [Subgroup.mem_bot]
    have hcox : fibreToCoxeter u = 1 := hu
    have hstate := schreierCoxeterHom_fibreToCoxeter_base u 1
    rw [hcox, map_one] at hstate
    have hinl : (SemidirectProduct.inl u : CyclicCoverGroup 1) = 1 := by
      have hcoord := congrArg (fun q : CoxeterState => q.2.2) hstate
      have hinv : (SemidirectProduct.inl u : CyclicCoverGroup 1)⁻¹ = 1 := by
        simpa using hcoord.symm
      exact inv_eq_one.mp hinv
    have hleft := congrArg
      (fun x : CyclicCoverGroup 1 => x.left) hinl
    simpa using hleft
  · exact bot_le

abbrev TitsCoordinates := Fin 4 → ℤ

/-- The even Coxeter word `X` acts by its displayed Tits matrix. -/
theorem tetrahedralTitsHom_coxeterX_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterX v = titsX *ᵥ v := by
  rw [coxeterX, map_mul, Equiv.Perm.mul_apply,
    tetrahedralTitsHom_simple, tetrahedralTitsHom_simple]
  simp only [simplePerm_apply, reflect, Matrix.mulVec_mulVec]
  have hmatrix : simpleMatrix 0 * simpleMatrix 3 = titsX := by decide
  rw [hmatrix]

/-- The even Coxeter word `Y` acts by its displayed Tits matrix. -/
theorem tetrahedralTitsHom_coxeterY_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterY v = titsY *ᵥ v := by
  rw [coxeterY, map_mul, Equiv.Perm.mul_apply,
    tetrahedralTitsHom_simple, tetrahedralTitsHom_simple]
  simp only [simplePerm_apply, reflect, Matrix.mulVec_mulVec]
  have hmatrix : simpleMatrix 0 * simpleMatrix 1 = titsY := by decide
  rw [hmatrix]

/-- The even Coxeter word `Z` acts by its displayed Tits matrix. -/
theorem tetrahedralTitsHom_coxeterZ_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterZ v = titsZ *ᵥ v := by
  rw [coxeterZ, map_mul, Equiv.Perm.mul_apply,
    tetrahedralTitsHom_simple, tetrahedralTitsHom_simple]
  simp only [simplePerm_apply, reflect, Matrix.mulVec_mulVec]
  have hmatrix : simpleMatrix 0 * simpleMatrix 2 = titsZ := by decide
  rw [hmatrix]

/-- The inverse Coxeter word `X⁻¹` acts by the inverse Tits matrix. -/
theorem tetrahedralTitsHom_coxeterX_inv_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterX⁻¹ v = titsXInv *ᵥ v := by
  rw [coxeterX, _root_.mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
    map_inv, map_inv, tetrahedralTitsHom_simple,
    tetrahedralTitsHom_simple, simplePerm_inv, simplePerm_inv]
  simp only [simplePerm_apply, reflect, Matrix.mulVec_mulVec]
  have hmatrix : simpleMatrix 3 * simpleMatrix 0 = titsXInv := by decide
  rw [hmatrix]

/-- The Coxeter word for the first fibre generator acts by `titsC`. -/
theorem tetrahedralTitsHom_coxeterC_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterC v = titsC *ᵥ v := by
  simp only [coxeterC, map_mul, Equiv.Perm.mul_apply]
  rw [tetrahedralTitsHom_coxeterX_inv_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterX_inv_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterX_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterX_apply]
  rw [titsC_eq_word]
  simp only [Matrix.mulVec_mulVec, mul_assoc]

/-- The Coxeter word for the stable letter acts by `titsT`. -/
theorem tetrahedralTitsHom_coxeterT_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterT v = titsT *ᵥ v := by
  simp only [coxeterT, map_mul, Equiv.Perm.mul_apply]
  rw [tetrahedralTitsHom_coxeterX_inv_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterX_inv_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterX_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterX_inv_apply,
    tetrahedralTitsHom_coxeterY_apply,
    tetrahedralTitsHom_coxeterZ_apply,
    tetrahedralTitsHom_coxeterX_apply]
  rw [titsT_eq_word]
  simp only [Matrix.mulVec_mulVec, mul_assoc]

/-- The Coxeter word for the second fibre generator acts by `titsB`. -/
theorem tetrahedralTitsHom_coxeterB_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterB v = titsB *ᵥ v := by
  rw [coxeterB, map_mul, map_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, map_inv]
  change Equiv.symm (tetrahedralTitsHom coxeterT)
      (tetrahedralTitsHom coxeterC
        (tetrahedralTitsHom coxeterT v)) = _
  apply (tetrahedralTitsHom coxeterT).injective
  rw [Equiv.apply_symm_apply, tetrahedralTitsHom_coxeterT_apply,
    tetrahedralTitsHom_coxeterC_apply,
    tetrahedralTitsHom_coxeterT_apply]
  simp only [Matrix.mulVec_mulVec]
  have hmatrix : titsC * titsT = titsT * titsB := by
    rw [← titsTInv_conj_titsC_titsT]
    calc
      titsC * titsT = (1 * titsC) * titsT := by rw [one_mul]
      _ = ((titsT * titsTInv) * titsC) * titsT := by
        rw [titsT_mul_inv]
      _ = (titsT * (titsTInv * titsC)) * titsT := by
        rw [mul_assoc titsT titsTInv titsC]
      _ = titsT * ((titsTInv * titsC) * titsT) := by
        rw [mul_assoc]
  rw [hmatrix]

/-- The inverse first fibre word acts by `titsCInv`. -/
theorem tetrahedralTitsHom_coxeterC_inv_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterC⁻¹ v = titsCInv *ᵥ v := by
  rw [map_inv]
  change Equiv.symm (tetrahedralTitsHom coxeterC) v = _
  apply (tetrahedralTitsHom coxeterC).injective
  rw [Equiv.apply_symm_apply, tetrahedralTitsHom_coxeterC_apply,
    Matrix.mulVec_mulVec, titsC_mul_inv]
  simp

/-- The inverse second fibre word acts by `titsBInv`. -/
theorem tetrahedralTitsHom_coxeterB_inv_apply (v : TitsCoordinates) :
    tetrahedralTitsHom coxeterB⁻¹ v = titsBInv *ᵥ v := by
  rw [map_inv]
  change Equiv.symm (tetrahedralTitsHom coxeterB) v = _
  apply (tetrahedralTitsHom coxeterB).injective
  rw [Equiv.apply_symm_apply, tetrahedralTitsHom_coxeterB_apply,
    Matrix.mulVec_mulVec, titsB_mul_inv]
  simp

/-- The honest special-linear lift of the free-fibre holonomy. -/
def fibreHolonomyLift : FibreGroup →* SL3 :=
  FreeGroup.lift
    ![holonomyCLift,
      holonomyTLift⁻¹ * holonomyCLift * holonomyTLift]

@[simp] theorem fibreHolonomyLift_generatorA :
    fibreHolonomyLift fibreGeneratorA = holonomyCLift := by
  simp [fibreHolonomyLift, fibreGeneratorA]

@[simp] theorem fibreHolonomyLift_generatorB :
    fibreHolonomyLift fibreGeneratorB =
      holonomyTLift⁻¹ * holonomyCLift * holonomyTLift := by
  simp [fibreHolonomyLift, fibreGeneratorB]

theorem fibreHolonomyLift_generatorA_inv :
    fibreHolonomyLift fibreGeneratorA⁻¹ = holonomyCLift⁻¹ := by
  rw [map_inv, fibreHolonomyLift_generatorA]

theorem fibreHolonomyLift_generatorB_inv :
    fibreHolonomyLift fibreGeneratorB⁻¹ =
      (holonomyTLift⁻¹ * holonomyCLift * holonomyTLift)⁻¹ := by
  rw [map_inv, fibreHolonomyLift_generatorB]

theorem fibreToCoxeter_generatorA_inv :
    fibreToCoxeter fibreGeneratorA⁻¹ = coxeterC⁻¹ := by
  rw [map_inv, fibreToCoxeter_generatorA]

theorem fibreToCoxeter_generatorB_inv :
    fibreToCoxeter fibreGeneratorB⁻¹ = coxeterB⁻¹ := by
  rw [map_inv, fibreToCoxeter_generatorB]

/-- Projecting the honest lift recovers exactly the given fibre holonomy. -/
theorem project_comp_fibreHolonomyLift :
    project.comp fibreHolonomyLift =
      sisterSubgroup.subtype.comp
        (cyclicCoverToHolonomy.comp SemidirectProduct.inl) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp only [MonoidHom.comp_apply]
    change project (fibreHolonomyLift fibreGeneratorA) =
      (cyclicCoverToHolonomy
        (SemidirectProduct.inl fibreGeneratorA) : PSL3)
    rw [fibreHolonomyLift_generatorA,
      cyclicCoverToHolonomy_fibreGeneratorA]
    rfl
  · simp only [MonoidHom.comp_apply]
    change project (fibreHolonomyLift fibreGeneratorB) =
      (cyclicCoverToHolonomy
        (SemidirectProduct.inl fibreGeneratorB) : PSL3)
    rw [fibreHolonomyLift_generatorB,
      cyclicCoverToHolonomy_fibreGeneratorB]
    rfl

/-- On every fibre word, the honest Hermitian action and the faithful
tetrahedral Tits action are conjugate by the integral intertwiner. -/
theorem fibreHolonomyLift_intertwines
    (u : FibreGroup) (v : TitsCoordinates) :
    bianchiHermitianRepresentation (fibreHolonomyLift u)
        (intertwiner *ᵥ v) =
      intertwiner *ᵥ
        (tetrahedralTitsHom (fibreToCoxeter u) v) := by
  refine FreeGroup.induction_on
    (motive := fun u : FibreGroup => ∀ v : TitsCoordinates,
      bianchiHermitianRepresentation (fibreHolonomyLift u)
          (intertwiner *ᵥ v) =
        intertwiner *ᵥ
          (tetrahedralTitsHom (fibreToCoxeter u) v))
    u ?_ ?_ ?_ ?_ v
  · intro v
    simp
  · intro i v
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change bianchiHermitianRepresentation
          (fibreHolonomyLift fibreGeneratorA)
          (intertwiner *ᵥ v) =
        intertwiner *ᵥ
          (tetrahedralTitsHom
            (fibreToCoxeter fibreGeneratorA) v)
      rw [fibreHolonomyLift_generatorA, fibreToCoxeter_generatorA,
        tetrahedralTitsHom_coxeterC_apply]
      exact holonomyCLift_intertwines_titsC v
    · change bianchiHermitianRepresentation
          (fibreHolonomyLift fibreGeneratorB)
          (intertwiner *ᵥ v) =
        intertwiner *ᵥ
          (tetrahedralTitsHom
            (fibreToCoxeter fibreGeneratorB) v)
      rw [fibreHolonomyLift_generatorB, fibreToCoxeter_generatorB,
        tetrahedralTitsHom_coxeterB_apply]
      exact holonomyBLift_intertwines_titsB v
  · intro i _hi v
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change bianchiHermitianRepresentation
          (fibreHolonomyLift fibreGeneratorA⁻¹)
          (intertwiner *ᵥ v) =
        intertwiner *ᵥ
          (tetrahedralTitsHom
            (fibreToCoxeter fibreGeneratorA⁻¹) v)
      rw [fibreHolonomyLift_generatorA_inv,
        fibreToCoxeter_generatorA_inv,
        tetrahedralTitsHom_coxeterC_inv_apply]
      exact holonomyCLift_inv_intertwines_titsCInv v
    · change bianchiHermitianRepresentation
          (fibreHolonomyLift fibreGeneratorB⁻¹)
          (intertwiner *ᵥ v) =
        intertwiner *ᵥ
          (tetrahedralTitsHom
            (fibreToCoxeter fibreGeneratorB⁻¹) v)
      rw [fibreHolonomyLift_generatorB_inv,
        fibreToCoxeter_generatorB_inv,
        tetrahedralTitsHom_coxeterB_inv_apply]
      exact holonomyBLift_inv_intertwines_titsBInv v
  · intro a b ha hb v
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [hb v, ha (tetrahedralTitsHom (fibreToCoxeter b) v)]

theorem project_fibreHolonomyLift_apply (u : FibreGroup) :
    project (fibreHolonomyLift u) =
      (cyclicCoverToHolonomy (SemidirectProduct.inl u) : PSL3) := by
  exact DFunLike.congr_fun project_comp_fibreHolonomyLift u

/-- The concrete holonomy is faithful on the rank-two free fibre. -/
theorem cyclicCoverToHolonomy_fibre_injective :
    Function.Injective
      (cyclicCoverToHolonomy.comp SemidirectProduct.inl) := by
  intro u v huv
  let w : FibreGroup := u * v⁻¹
  have hproject_uv :
      project (fibreHolonomyLift u) =
        project (fibreHolonomyLift v) := by
    rw [project_fibreHolonomyLift_apply,
      project_fibreHolonomyLift_apply]
    exact congrArg (fun x : sisterSubgroup => (x : PSL3)) huv
  have hproject_w : project (fibreHolonomyLift w) = 1 := by
    dsimp only [w]
    simp only [map_mul, map_inv]
    rw [hproject_uv]
    exact mul_inv_cancel _
  have htits : tetrahedralTitsHom (fibreToCoxeter w) = 1 := by
    apply Equiv.ext
    intro x
    apply intertwiner_mulVec_injective
    change intertwiner *ᵥ
        (tetrahedralTitsHom (fibreToCoxeter w) x) =
      intertwiner *ᵥ x
    have hintertwines := fibreHolonomyLift_intertwines w x
    have hidentity :=
      bianchiHermitianRepresentation_eq_self_of_project_eq_one
        (fibreHolonomyLift w) hproject_w (intertwiner *ᵥ x)
    rw [hidentity] at hintertwines
    exact hintertwines.symm
  have hcox : fibreToCoxeter w = 1 := by
    apply tetrahedralTitsHom_injective
    rw [map_one]
    exact htits
  have hw : w = 1 := by
    apply fibreToCoxeter_injective
    simpa using hcox
  apply eq_of_mul_inv_eq_one
  simpa [w] using hw

/-- The concrete sister holonomy has trivial kernel. -/
theorem cyclicCoverToHolonomy_injective :
    Function.Injective cyclicCoverToHolonomy :=
  cyclicCoverToHolonomy_injective_of_fibre_injective
    cyclicCoverToHolonomy_fibre_injective

/-- The explicit mapping-torus group is exactly the concrete index-twelve
sister subgroup. -/
theorem cyclicCoverToHolonomy_bijective :
    Function.Bijective cyclicCoverToHolonomy :=
  ⟨cyclicCoverToHolonomy_injective,
    cyclicCoverToHolonomy_surjective⟩

end

end Submission.Section7SisterHolonomyFaithful
