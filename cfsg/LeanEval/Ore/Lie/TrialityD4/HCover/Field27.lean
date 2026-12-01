module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# A concrete model of `𝔽₂₇`

`V = 𝔽₃[x]/(x³ - x + 1)` with decidable arithmetic, whose field axioms are checked by
`decide +kernel`. Used to evaluate the witness table of `HCover.Table`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.HCover

/-- Concrete model of `F₂₇ = F₃[x]/(x³ - x + 1)`: coordinates `c₀ + c₁ x + c₂ x²`. -/
@[ext] structure V where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

def V.ofNat (n : ℕ) : V := ⟨(n % 3 : ℕ), (n / 3 % 3 : ℕ), (n / 9 % 3 : ℕ)⟩

instance : Fintype V :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun v => (v.a, v.b, v.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Add V := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩⟩
instance : Neg V := ⟨fun u => ⟨-u.a, -u.b, -u.c⟩⟩
instance : Zero V := ⟨⟨0, 0, 0⟩⟩
instance : One V := ⟨⟨1, 0, 0⟩⟩
/-- Multiplication modulo `x³ = x - 1`. -/
instance : Mul V := ⟨fun u v =>
  let p0 := u.a * v.a
  let p1 := u.a * v.b + u.b * v.a
  let p2 := u.a * v.c + u.b * v.b + u.c * v.a
  let p3 := u.b * v.c + u.c * v.b
  let p4 := u.c * v.c
  ⟨p0 - p3, p1 + p3 - p4, p2 + p4⟩⟩

/-- Inverse by search (a field of 27 elements). -/
def V.inv (u : V) : V :=
  (List.range 27).foldl (fun r n => if (V.ofNat n) * u = 1 then V.ofNat n else r) 0


theorem V.add_assoc' : ∀ x y z : V, x + y + z = x + (y + z) := by decide +kernel
theorem V.add_comm' : ∀ x y : V, x + y = y + x := by decide +kernel
theorem V.zero_add' : ∀ x : V, 0 + x = x := by decide +kernel
theorem V.neg_add' : ∀ x : V, -x + x = 0 := by decide +kernel
theorem V.mul_assoc' : ∀ x y z : V, x * y * z = x * (y * z) := by decide +kernel
theorem V.mul_comm' : ∀ x y : V, x * y = y * x := by decide +kernel
theorem V.one_mul' : ∀ x : V, 1 * x = x := by decide +kernel
theorem V.left_distrib' : ∀ x y z : V, x * (y + z) = x * y + x * z := by decide +kernel
theorem V.mul_inv' : ∀ x : V, x ≠ 0 → x * x.inv = 1 := by decide +kernel

instance : Field V where
  add_assoc := V.add_assoc'
  zero_add := V.zero_add'
  add_zero := fun x => by rw [V.add_comm']; exact V.zero_add' x
  add_comm := V.add_comm'
  neg_add_cancel := V.neg_add'
  mul_assoc := V.mul_assoc'
  one_mul := V.one_mul'
  mul_one := fun x => by rw [V.mul_comm']; exact V.one_mul' x
  mul_comm := V.mul_comm'
  left_distrib := V.left_distrib'
  right_distrib := fun x y z => by rw [V.mul_comm', V.left_distrib', V.mul_comm' z, V.mul_comm' z]
  zero_mul := fun x => by revert x; decide +kernel
  mul_zero := fun x => by revert x; decide +kernel
  nsmul := nsmulRec
  zsmul := zsmulRec
  inv := V.inv
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  mul_inv_cancel := V.mul_inv'
  inv_zero := by decide +kernel
  nnqsmul := _
  qsmul := _

theorem V.card : Fintype.card V = 27 := by decide +kernel

end CFSG.LeanEval.Ore.HCover
