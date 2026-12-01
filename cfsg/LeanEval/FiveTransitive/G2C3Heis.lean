module

public import LeanEval.FiveTransitive.HeisCtr
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Tactic.Ring

public section

/-! The Heisenberg group `H(F) = {(a,b,c)}` with `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+κ b a')`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive

@[ext] structure Heis3 (F : Type) [Field F] (κ : F) where
  a : F
  b : F
  c : F

namespace Heis3

variable {F : Type} [Field F] {κ : F}

instance : Mul (Heis3 F κ) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + κ * x.b * y.a⟩⟩
instance : One (Heis3 F κ) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis3 F κ) := ⟨fun x => ⟨-x.a, -x.b, -x.c + κ * x.b * x.a⟩⟩

@[simp] theorem mul_a (x y : Heis3 F κ) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Heis3 F κ) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Heis3 F κ) : (x * y).c = x.c + y.c + κ * x.b * y.a := rfl
@[simp] theorem one_a : (1 : Heis3 F κ).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis3 F κ).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis3 F κ).c = 0 := rfl
@[simp] theorem inv_a (x : Heis3 F κ) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_b (x : Heis3 F κ) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : Heis3 F κ) : x⁻¹.c = -x.c + κ * x.b * x.a := rfl

instance : Group (Heis3 F κ) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

/-- Commutator formula. -/
theorem comm_eq (x y : Heis3 F κ) : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, κ * (x.b * y.a - y.b * x.a)⟩ := by
  ext <;> simp <;> ring

end Heis3


/-- Data of the radical `E = ⟨x₀,x₁,x₂,x₃,z⟩`, `[x₀(a),x₃(b)] = z(ε a b)`, all other generators commuting. -/
structure HD (K F : Type) [Group K] [Field F] where
  x : Fin 4 → Multiplicative F →* K
  z : Multiplicative F →* K
  ε : F
  hε : ε ≠ 0
  hz : Function.Injective z
  hcomm : ∀ (i j : Fin 4) (a b : F),
    x i (Multiplicative.ofAdd a) * x j (Multiplicative.ofAdd b) * (x i (Multiplicative.ofAdd a))⁻¹ *
      (x j (Multiplicative.ofAdd b))⁻¹ =
    if i = 0 ∧ j = 3 then z (Multiplicative.ofAdd (ε * a * b))
    else if i = 3 ∧ j = 0 then z (Multiplicative.ofAdd (-(ε * a * b))) else 1
  hzc : ∀ (i : Fin 4) (a c : Multiplicative F), Commute (x i a) (z c)

namespace HD

variable {K F : Type} [Group K] [Field F] (D : HD K F)

abbrev X (i : Fin 4) (a : F) : K := D.x i (Multiplicative.ofAdd a)
abbrev Zc (c : F) : K := D.z (Multiplicative.ofAdd c)

theorem Zc_add (a b : F) : D.Zc (a + b) = D.Zc a * D.Zc b := by simp [Zc, ofAdd_add]
theorem Zc_zero : D.Zc 0 = 1 := by simp [Zc]
theorem Zc_neg (a : F) : D.Zc (-a) = (D.Zc a)⁻¹ := by simp [Zc, ofAdd_neg]
theorem X_add (i : Fin 4) (a b : F) : D.X i (a + b) = D.X i a * D.X i b := by simp [X, ofAdd_add]
theorem X_zero (i : Fin 4) : D.X i 0 = 1 := by simp [X]
theorem X_neg (i : Fin 4) (a : F) : D.X i (-a) = (D.X i a)⁻¹ := by simp [X, ofAdd_neg]

theorem comm_Z (i : Fin 4) (a c : F) : Commute (D.X i a) (D.Zc c) := D.hzc i _ _
theorem comm_ZZ (a c : F) : Commute (D.Zc a) (D.Zc c) := by
  show D.Zc a * D.Zc c = D.Zc c * D.Zc a
  rw [← D.Zc_add, ← D.Zc_add, add_comm]

theorem commute_X {i j : Fin 4} (h : ¬ (i = 0 ∧ j = 3)) (h' : ¬ (i = 3 ∧ j = 0)) (a b : F) :
    Commute (D.X i a) (D.X j b) := by
  have := D.hcomm i j a b
  rw [if_neg h, if_neg h'] at this
  show D.X i a * D.X j b = D.X j b * D.X i a
  have h2 : D.X i a * D.X j b = 1 * D.X j b * D.X i a := by
    have := congrArg (fun g => g * D.X j b * D.X i a) this
    simpa [mul_assoc] using this
  simpa using h2

theorem X3_X0 (a b : F) : D.X 3 b * D.X 0 a = D.X 0 a * D.X 3 b * D.Zc (-(D.ε * a * b)) := by
  have h := D.hcomm 0 3 a b
  rw [if_pos ⟨rfl, rfl⟩] at h
  have h2 : D.X 0 a * D.X 3 b = D.Zc (D.ε * a * b) * (D.X 3 b * D.X 0 a) := by
    have := congrArg (fun g => g * D.X 3 b * D.X 0 a) h
    simpa [mul_assoc] using this
  have h3 : D.X 3 b * D.X 0 a = (D.Zc (D.ε * a * b))⁻¹ * (D.X 0 a * D.X 3 b) := by
    rw [h2, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [h3, ← D.Zc_neg]
  exact ((D.comm_Z 0 a _).mul_left (D.comm_Z 3 b _)).eq.symm


theorem Zc_comm_X (i : Fin 4) (a c : F) : D.Zc c * D.X i a = D.X i a * D.Zc c :=
  (D.comm_Z i a c).symm.eq

/-- The hom from the Heisenberg group `(a,b,c) ↦ x₀(a) x₃(b) z(c)`. -/
@[expose] def ιH : Heis3 F (-D.ε) →* K where
  toFun h := D.X 0 h.a * D.X 3 h.b * D.Zc h.c
  map_one' := by simp [Heis3.one_a, Heis3.one_b, Heis3.one_c, X_zero, Zc_zero]
  map_mul' h h' := by
    simp only [Heis3.mul_a, Heis3.mul_b, Heis3.mul_c]
    have e30 := D.X3_X0 h'.a h.b
    have key : D.X 0 h.a * D.X 3 h.b * D.Zc h.c * (D.X 0 h'.a * D.X 3 h'.b * D.Zc h'.c) =
        D.X 0 h.a * (D.X 3 h.b * D.X 0 h'.a) * D.X 3 h'.b * (D.Zc h.c * D.Zc h'.c) := by
      calc _ = D.X 0 h.a * D.X 3 h.b * (D.Zc h.c * D.X 0 h'.a) * D.X 3 h'.b * D.Zc h'.c := by
            simp only [mul_assoc]
        _ = D.X 0 h.a * D.X 3 h.b * (D.X 0 h'.a * D.Zc h.c) * D.X 3 h'.b * D.Zc h'.c := by
            rw [D.Zc_comm_X]
        _ = D.X 0 h.a * (D.X 3 h.b * D.X 0 h'.a) * (D.Zc h.c * D.X 3 h'.b) * D.Zc h'.c := by
            simp only [mul_assoc]
        _ = D.X 0 h.a * (D.X 3 h.b * D.X 0 h'.a) * (D.X 3 h'.b * D.Zc h.c) * D.Zc h'.c := by
            rw [D.Zc_comm_X]
        _ = _ := by simp only [mul_assoc]
    symm
    rw [key, e30]
    have hc : D.Zc (-(D.ε * h'.a * h.b)) * D.X 3 h'.b = D.X 3 h'.b * D.Zc (-(D.ε * h'.a * h.b)) :=
      D.Zc_comm_X _ _ _
    calc D.X 0 h.a * (D.X 0 h'.a * D.X 3 h.b * D.Zc (-(D.ε * h'.a * h.b))) * D.X 3 h'.b *
          (D.Zc h.c * D.Zc h'.c)
        = D.X 0 h.a * D.X 0 h'.a * D.X 3 h.b * (D.Zc (-(D.ε * h'.a * h.b)) * D.X 3 h'.b) *
          (D.Zc h.c * D.Zc h'.c) := by simp only [mul_assoc]
      _ = D.X 0 h.a * D.X 0 h'.a * D.X 3 h.b * D.X 3 h'.b *
          (D.Zc (-(D.ε * h'.a * h.b)) * (D.Zc h.c * D.Zc h'.c)) := by rw [hc]; simp only [mul_assoc]
      _ = D.X 0 (h.a + h'.a) * D.X 3 (h.b + h'.b) * D.Zc (h.c + h'.c + -D.ε * h.b * h'.a) := by
          rw [D.X_add, D.X_add, ← D.Zc_add, ← D.Zc_add]
          have : -(D.ε * h'.a * h.b) + (h.c + h'.c) = h.c + h'.c + -D.ε * h.b * h'.a := by ring
          rw [this]; simp only [mul_assoc]


theorem commute_X_01 (i j : Fin 4) (hij : (i, j) ≠ ((0 : Fin 4), (3 : Fin 4))) (hij' : (i, j) ≠ ((3 : Fin 4), (0 : Fin 4)))
    (a b : F) : Commute (D.X i a) (D.X j b) :=
  D.commute_X (fun h => hij (by rw [h.1, h.2])) (fun h => hij' (by rw [h.1, h.2])) a b

/-- The hom `(r₁, r₂) ↦ x₁(r₁) x₂(r₂)`. -/
@[expose] def ιR : Multiplicative (F × F) →* K where
  toFun r := D.X 1 (Multiplicative.toAdd r).1 * D.X 2 (Multiplicative.toAdd r).2
  map_one' := by simp [X_zero]
  map_mul' r r' := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, D.X_add]
    have h : D.X 2 (Multiplicative.toAdd r).2 * D.X 1 (Multiplicative.toAdd r').1 =
        D.X 1 (Multiplicative.toAdd r').1 * D.X 2 (Multiplicative.toAdd r).2 :=
      (D.commute_X (i := 2) (j := 1) (by decide) (by decide) _ _).eq
    calc D.X 1 (Multiplicative.toAdd r).1 * D.X 1 (Multiplicative.toAdd r').1 *
          (D.X 2 (Multiplicative.toAdd r).2 * D.X 2 (Multiplicative.toAdd r').2)
        = D.X 1 (Multiplicative.toAdd r).1 * (D.X 1 (Multiplicative.toAdd r').1 *
          D.X 2 (Multiplicative.toAdd r).2) * D.X 2 (Multiplicative.toAdd r').2 := by
            simp only [mul_assoc]
      _ = D.X 1 (Multiplicative.toAdd r).1 * (D.X 2 (Multiplicative.toAdd r).2 *
          D.X 1 (Multiplicative.toAdd r').1) * D.X 2 (Multiplicative.toAdd r').2 := by rw [h]
      _ = _ := by simp only [mul_assoc]

theorem commute_ιH_ιR (h : Heis3 F (-D.ε)) (r : Multiplicative (F × F)) :
    Commute (D.ιH h) (D.ιR r) := by
  have h01 : ∀ a b, Commute (D.X 0 a) (D.X 1 b) := fun a b => D.commute_X (by decide) (by decide) a b
  have h02 : ∀ a b, Commute (D.X 0 a) (D.X 2 b) := fun a b => D.commute_X (by decide) (by decide) a b
  have h31 : ∀ a b, Commute (D.X 3 a) (D.X 1 b) := fun a b => D.commute_X (by decide) (by decide) a b
  have h32 : ∀ a b, Commute (D.X 3 a) (D.X 2 b) := fun a b => D.commute_X (by decide) (by decide) a b
  show Commute (D.X 0 h.a * D.X 3 h.b * D.Zc h.c)
    (D.X 1 (Multiplicative.toAdd r).1 * D.X 2 (Multiplicative.toAdd r).2)
  exact Commute.mul_left (Commute.mul_left (Commute.mul_right (h01 _ _) (h02 _ _))
    (Commute.mul_right (h31 _ _) (h32 _ _)))
    (Commute.mul_right (D.comm_Z 1 _ _).symm (D.comm_Z 2 _ _).symm)


/-- The product hom. -/
@[expose] def ι : Heis3 F (-D.ε) × Multiplicative (F × F) →* K where
  toFun p := D.ιH p.1 * D.ιR p.2
  map_one' := by simp
  map_mul' p p' := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    have := (D.commute_ιH_ιR p'.1 p.2).eq
    calc D.ιH p.1 * D.ιH p'.1 * (D.ιR p.2 * D.ιR p'.2)
        = D.ιH p.1 * (D.ιH p'.1 * D.ιR p.2) * D.ιR p'.2 := by simp only [mul_assoc]
      _ = D.ιH p.1 * (D.ιR p.2 * D.ιH p'.1) * D.ιR p'.2 := by rw [this]
      _ = _ := by simp only [mul_assoc]

theorem ι_apply (h : Heis3 F (-D.ε)) (r : Multiplicative (F × F)) :
    D.ι (h, r) = D.ιH h * D.ιR r := rfl

theorem ι_pair (h : Heis3 F (-D.ε)) (r : Multiplicative (F × F)) :
    D.ι (h, r) = D.X 0 h.a * D.X 3 h.b * D.Zc h.c * (D.X 1 (Multiplicative.toAdd r).1 * D.X 2 (Multiplicative.toAdd r).2) :=
  D.ι_apply h r

/-- Projection to the `(a₀, a₃)` coordinates. -/
@[expose] def projP : Heis3 F (-D.ε) × Multiplicative (F × F) →* Multiplicative (F × F) where
  toFun p := Multiplicative.ofAdd (p.1.a, p.1.b)
  map_one' := rfl
  map_mul' p p' := by
    show Multiplicative.ofAdd ((p.1 * p'.1).a, (p.1 * p'.1).b) = _
    simp only [Heis3.mul_a, Heis3.mul_b]
    rfl

end HD

end CFSG.Applications.LeanEval.FiveTransitive
