module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Group

@[expose] public section

/-! Explicit integer-indexed free basis for the kernel of one exponent sum. -/

namespace Submission.FreeGroupIntegerKernel

open FreeGroup SemidirectProduct

variable (ι : Type*)

abbrev Total := FreeGroup (Option ι)
abbrev Fibre := FreeGroup (ℤ × ι)

/-- Integer translation of the labels in the free fibre. -/
def shiftLabels (z : ℤ) : (ℤ × ι) ≃ (ℤ × ι) where
  toFun p := (z + p.1, p.2)
  invFun p := (-z + p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def shift : Multiplicative ℤ →* MulAut (Fibre ι) where
  toFun z := FreeGroup.freeGroupCongr (shiftLabels ι z.toAdd)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro p
    simp [FreeGroup.freeGroupCongr, shiftLabels]
  map_mul' z w := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro p
    simp [FreeGroup.freeGroupCongr, shiftLabels, add_assoc]

abbrev Extension := Fibre ι ⋊[shift ι] Multiplicative ℤ

/-- The stable letter is `none`; the other generators have degree zero. -/
def degree : Total ι →* Multiplicative ℤ :=
  FreeGroup.lift (fun | none => Multiplicative.ofAdd 1 | some _ => 1)

def stable : Total ι := FreeGroup.of none

def baseHom : Multiplicative ℤ →* Total ι where
  toFun z := stable ι ^ z.toAdd
  map_one' := by simp
  map_mul' z w := by simp [zpow_add]

def fibreHom : Fibre ι →* Total ι :=
  FreeGroup.lift (fun p => stable ι ^ p.1 * FreeGroup.of (some p.2) * (stable ι ^ p.1)⁻¹)

def encode : Total ι →* Extension ι := FreeGroup.lift
  (fun | none => SemidirectProduct.inr (Multiplicative.ofAdd 1)
       | some i => SemidirectProduct.inl (FreeGroup.of (0, i)))

/-- The translated fibre letters are conjugates by the stable letter. -/
theorem fibreHom_shift (z : Multiplicative ℤ) :
    (fibreHom ι).comp (shift ι z).toMonoidHom =
      (MulAut.conj (baseHom ι z)).toMonoidHom.comp (fibreHom ι) := by
  apply FreeGroup.ext_hom
  intro p
  have hs : (shift ι z) (FreeGroup.of p) = FreeGroup.of (z.toAdd + p.1, p.2) := by
    simp [shift, FreeGroup.freeGroupCongr, shiftLabels]
  change fibreHom ι ((shift ι z) (FreeGroup.of p)) =
    baseHom ι z * fibreHom ι (FreeGroup.of p) * (baseHom ι z)⁻¹
  rw [hs]
  simp only [fibreHom, FreeGroup.lift_apply_of]
  change stable ι ^ (z.toAdd + p.1) * FreeGroup.of (some p.2) *
      (stable ι ^ (z.toAdd + p.1))⁻¹ =
    stable ι ^ z.toAdd *
      (stable ι ^ p.1 * FreeGroup.of (some p.2) * (stable ι ^ p.1)⁻¹) *
      (stable ι ^ z.toAdd)⁻¹
  rw [zpow_add]
  group

def decode : Extension ι →* Total ι :=
  SemidirectProduct.lift (fibreHom ι) (baseHom ι) (fibreHom_shift ι)

@[simp] theorem encode_none : encode ι (FreeGroup.of none) =
    SemidirectProduct.inr (Multiplicative.ofAdd 1) := FreeGroup.lift_apply_of

@[simp] theorem encode_some (i : ι) : encode ι (FreeGroup.of (some i)) =
    SemidirectProduct.inl (FreeGroup.of (0, i)) := FreeGroup.lift_apply_of

@[simp] theorem decode_inl (x : Fibre ι) : decode ι (SemidirectProduct.inl x) = fibreHom ι x :=
  SemidirectProduct.lift_inl _ _ _ _

@[simp] theorem decode_inr (z : Multiplicative ℤ) :
    decode ι (SemidirectProduct.inr z) = stable ι ^ z.toAdd :=
  SemidirectProduct.lift_inr _ _ _ _

@[simp] theorem encode_stable_zpow (n : ℤ) :
    encode ι (stable ι ^ n) = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
  rw [map_zpow]
  change (SemidirectProduct.inr (Multiplicative.ofAdd 1) : Extension ι) ^ n = _
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ) = n
  simp

theorem decode_comp_encode : (decode ι).comp (encode ι) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp [decode, encode, fibreHom, baseHom, stable]

theorem encode_fibreHom : (encode ι).comp (fibreHom ι) = SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  rintro ⟨n, i⟩
  change encode ι (fibreHom ι (FreeGroup.of (n, i))) = SemidirectProduct.inl _
  rw [fibreHom, FreeGroup.lift_apply_of, (encode ι).map_mul, (encode ι).map_mul,
    (encode ι).map_inv, encode_stable_zpow, encode_some]
  have hs : (shift ι (Multiplicative.ofAdd n)) (FreeGroup.of (0, i)) =
      FreeGroup.of (n, i) := by simp [shift, FreeGroup.freeGroupCongr, shiftLabels]
  have h := SemidirectProduct.inl_aut (φ := shift ι) (Multiplicative.ofAdd n)
    (FreeGroup.of (0, i))
  rw [hs] at h
  simpa only [(SemidirectProduct.inr : Multiplicative ℤ →* Extension ι).map_inv] using h.symm

theorem encode_comp_decode : (encode ι).comp (decode ι) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro x
    change encode ι (decode ι (SemidirectProduct.inl x)) = SemidirectProduct.inl x
    rw [decode_inl]
    exact DFunLike.congr_fun (encode_fibreHom ι) x
  · apply MonoidHom.ext
    intro z
    change encode ι (decode ι (SemidirectProduct.inr z)) = SemidirectProduct.inr z
    rw [decode_inr, encode_stable_zpow]
    rfl

theorem degree_eq_right_encode : degree ι = SemidirectProduct.rightHom.comp (encode ι) := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp [degree, encode]

/-- The free group splits over the exponent of the distinguished generator. -/
def equivExtension : Total ι ≃* Extension ι where
  toFun := encode ι
  invFun := decode ι
  left_inv x := DFunLike.congr_fun (decode_comp_encode ι) x
  right_inv x := DFunLike.congr_fun (encode_comp_decode ι) x
  map_mul' := (encode ι).map_mul

/-- The exact degree kernel, with its integer-indexed free basis. -/
def kernelEquiv : Fibre ι ≃* (degree ι).ker where
  toFun x := ⟨fibreHom ι x, by
    rw [MonoidHom.mem_ker, degree_eq_right_encode]
    change SemidirectProduct.rightHom ((encode ι).comp (fibreHom ι) x) = 1
    rw [encode_fibreHom]
    simp⟩
  invFun x := (encode ι x.1).left
  left_inv x := by
    have h := DFunLike.congr_fun (encode_fibreHom ι) x
    exact congrArg SemidirectProduct.left h
  right_inv x := by
    apply Subtype.ext
    have hx : (encode ι x.1).right = 1 := by
      calc
        (encode ι x.1).right = degree ι x.1 :=
          (DFunLike.congr_fun (degree_eq_right_encode ι) x.1).symm
        _ = 1 := x.property
    have h := DFunLike.congr_fun (decode_comp_encode ι) x.1
    change fibreHom ι (encode ι x.1).left = x.1
    simpa [decode, SemidirectProduct.lift, baseHom, hx] using h
  map_mul' x y := Subtype.ext ((fibreHom ι).map_mul x y)

@[simp] theorem kernelEquiv_of (n : ℤ) (i : ι) :
    ((kernelEquiv ι (FreeGroup.of (n, i)) : (degree ι).ker) : Total ι) =
      stable ι ^ n * FreeGroup.of (some i) * (stable ι ^ n)⁻¹ :=
  FreeGroup.lift_apply_of

end Submission.FreeGroupIntegerKernel
