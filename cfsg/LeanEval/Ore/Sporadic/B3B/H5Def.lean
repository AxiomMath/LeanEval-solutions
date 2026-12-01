module

public import LeanEval.Ore.Sporadic.B3B.HeisAut
public import LeanEval.Ore.Sporadic.B3B.NineRed
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import LeanEval.Ore.Sporadic.B3B.NineGood

/-!
# H5a: the action of `Mod = V ⋊ S` on `Heis frmA` by automorphisms trivial on the centre
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the alternating form `frm` as an `AltForm` -/
@[expose] def frmA : AltForm V where
  B := Matrix.toBilin' frm
  alt := fun v => by rw [Matrix.toBilin'_apply']; exact Om_self v

theorem frmA_B (v w : V) : frmA.B v w = Om v w := by
  show Matrix.toBilin' frm v w = _
  rw [Matrix.toBilin'_apply']; rfl

/-- the linear automorphism of `V` given by `A ∈ S` -/
@[expose] def sLin (A : S) : V ≃ₗ[F3] V where
  toFun := act A
  map_add' := act_add A
  map_smul' c v := by simpa using act_smul A c v
  invFun := act A⁻¹
  left_inv v := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv v := by rw [← act_mul, mul_inv_cancel, act_one]

theorem sLin_apply (A : S) (v : V) : sLin A v = act A v := rfl

theorem sLin_symp (A : S) : ∀ v w, frmA.B (sLin A v) (sLin A w) = frmA.B v w := by
  intro v w; rw [frmA_B, frmA_B]; exact Om_act A v w

/-- `(u, A)` acts on `Heis` by `y ↦ ((A y.v), y.a + Om u (A y.v))` -/
@[expose] def iotaAut (X : Mod) : MulAut (Heis frmA) where
  toFun y := ⟨act X.A y.v, y.a + Om X.u (act X.A y.v)⟩
  invFun y := ⟨act X.A⁻¹ y.v, y.a - Om X.u y.v⟩
  left_inv y := by
    ext
    · simp only [← act_mul, inv_mul_cancel, act_one]
    · simp
  right_inv y := by
    ext
    · simp only [← act_mul, mul_inv_cancel, act_one]
    · simp only [← act_mul, mul_inv_cancel, act_one]; ring
  map_mul' y z := by
    ext
    · simp [Heis.mul_def, act_add]
    · simp only [Heis.mul_def, frmA_B, act_add, Om_add_right, Om_act]
      ring

theorem iotaAut_apply (X : Mod) (y : Heis frmA) :
    iotaAut X y = ⟨act X.A y.v, y.a + Om X.u (act X.A y.v)⟩ := rfl

/-- the action as a homomorphism -/
@[expose] def iota : Mod →* MulAut (Heis frmA) :=
  MonoidHom.mk' iotaAut (by
    intro X Y
    ext y : 1
    refine Heis.ext ?_ ?_
    · show act (X * Y).A y.v = act X.A (act Y.A y.v)
      simp [Mod.mul_def, act_mul]
    · show y.a + Om (X * Y).u (act (X * Y).A y.v) = _
      simp only [Mod.mul_def, MulAut.mul_apply, iotaAut_apply, act_mul, act_add, Om_add_left, Om_act]
      ring)

theorem iota_apply (X : Mod) (y : Heis frmA) :
    iota X y = ⟨act X.A y.v, y.a + Om X.u (act X.A y.v)⟩ := rfl

theorem Om_nondeg (v : V) (h : ∀ w, Om v w = 0) : v = 0 := by
  have h2 : ∀ x : ZMod 3, 2 * x = 0 → x = 0 := by decide
  have e : ∀ j : Fin 8, Om v (Pi.single j 1) =
      (if j = 4 then v 0 else 0) + (if j = 0 then 2 * v 4 else 0) + (if j = 5 then v 1 else 0) +
      (if j = 1 then 2 * v 5 else 0) + (if j = 6 then v 2 else 0) + (if j = 2 then 2 * v 6 else 0) +
      (if j = 7 then v 3 else 0) + (if j = 3 then 2 * v 7 else 0) := by
    intro j
    rw [Om_expl]
    fin_cases j <;> simp [Pi.single_apply]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  rw [h] at e0 e1 e2 e3 e4 e5 e6 e7
  simp at e0 e1 e2 e3 e4 e5 e6 e7
  funext k
  fin_cases k
  · exact e4.symm
  · exact e5.symm
  · exact e6.symm
  · exact e7.symm
  · exact e0.symm.resolve_right (by decide)
  · exact e1.symm.resolve_right (by decide)
  · exact e2.symm.resolve_right (by decide)
  · exact e3.symm.resolve_right (by decide)

theorem frmA_nondeg : frmA.B.Nondegenerate := by
  refine ⟨fun m hm => Om_nondeg m fun w => by rw [← frmA_B]; exact hm w, fun m hm => ?_⟩
  refine Om_nondeg m fun w => ?_
  have := hm w
  rw [frmA_B] at this
  rw [Om_comm, this, neg_zero]

theorem iota_injective : Function.Injective iota := by
  intro X Y h
  have hv : ∀ v, act X.A v = act Y.A v := by
    intro v
    have := congrArg Heis.v (DFunLike.congr_fun h ⟨v, 0⟩)
    simpa [iota_apply] using this
  have hA : X.A = Y.A := by
    apply Subtype.ext; apply Units.ext
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    simpa [act, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hu : X.u = Y.u := by
    have key : ∀ v, Om X.u (act X.A v) = Om Y.u (act X.A v) := by
      intro v
      have := congrArg Heis.a (DFunLike.congr_fun h ⟨v, 0⟩)
      simp only [iota_apply, ← hA] at this
      simpa using this
    apply sub_eq_zero.1
    apply Om_nondeg
    intro w
    have := key (act X.A⁻¹ w)
    rw [← act_mul, mul_inv_cancel, act_one] at this
    rw [Om_sub_left, this, sub_self]
  exact Mod.ext' hu hA

theorem Heis.cen_pow (n : ℕ) : (Heis.cen (1 : F3) : Heis frmA) ^ n = Heis.cen (n : F3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine Heis.ext ?_ ?_ <;> simp [Heis.mul_def, Heis.cen]


end CFSG.LeanEval.Ore.B3B
