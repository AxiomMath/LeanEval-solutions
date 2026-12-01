module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupIntegerKernel

@[expose] public section

/-! A concrete basis for the kernel of the homomorphism sending every free generator to one. -/

namespace Submission.FreeGroupAugmentationKernel

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Transport exact homomorphism kernels along an equivalence. -/
def kernelCongr (e : G ≃* H) (f : G →* K) (g : H →* K)
    (he : ∀ x, g (e x) = f x) : f.ker ≃* g.ker where
  toFun x := ⟨e x.1, by rw [MonoidHom.mem_ker, he]; exact x.property⟩
  invFun y := ⟨e.symm y.1, by
    rw [MonoidHom.mem_ker, ← he, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (e.map_mul x.1 y.1)

variable (α : Type*) [DecidableEq α] (a₀ : α)

abbrev Other := {a : α // a ≠ a₀}

def augmentation : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

def changeHom : FreeGroup (Option (Other α a₀)) →* FreeGroup α :=
  FreeGroup.lift fun
    | none => FreeGroup.of a₀
    | some a => FreeGroup.of a.1 * (FreeGroup.of a₀)⁻¹

def unchangeHom : FreeGroup α →* FreeGroup (Option (Other α a₀)) :=
  FreeGroup.lift (fun a => if h : a = a₀ then FreeGroup.of none
    else FreeGroup.of (some ⟨a, h⟩) * FreeGroup.of none)

theorem unchange_comp_change :
    (unchangeHom α a₀).comp (changeHom α a₀) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  cases a with
  | none => simp [changeHom, unchangeHom]
  | some a => simp [changeHom, unchangeHom, a.property]

theorem change_comp_unchange :
    (changeHom α a₀).comp (unchangeHom α a₀) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  by_cases ha : a = a₀
  · subst a; simp [changeHom, unchangeHom]
  · simp [changeHom, unchangeHom, ha]

/-- Replace every nondistinguished generator by its difference with the distinguished one. -/
def changeBasis : FreeGroup (Option (Other α a₀)) ≃* FreeGroup α where
  toFun := changeHom α a₀
  invFun := unchangeHom α a₀
  left_inv x := DFunLike.congr_fun (unchange_comp_change α a₀) x
  right_inv x := DFunLike.congr_fun (change_comp_unchange α a₀) x
  map_mul' := (changeHom α a₀).map_mul

omit [DecidableEq α] in
theorem augmentation_change :
    (augmentation α).comp (changeHom α a₀) =
      FreeGroupIntegerKernel.degree (Other α a₀) := by
  apply FreeGroup.ext_hom
  intro a
  cases a <;> simp [augmentation, changeHom, FreeGroupIntegerKernel.degree]

/-- The augmentation kernel basis is indexed by integer translates of the other generators. -/
def kernelEquiv : FreeGroup (ℤ × Other α a₀) ≃* (augmentation α).ker :=
  (FreeGroupIntegerKernel.kernelEquiv (Other α a₀)).trans
    (kernelCongr (changeBasis α a₀) (FreeGroupIntegerKernel.degree (Other α a₀))
      (augmentation α) (fun x => DFunLike.congr_fun (augmentation_change α a₀) x))

@[simp] theorem kernelEquiv_of (m : ℤ) (a : Other α a₀) :
    ((kernelEquiv α a₀ (FreeGroup.of (m, a)) : (augmentation α).ker) : FreeGroup α) =
      FreeGroup.of a₀ ^ m * FreeGroup.of a.1 * FreeGroup.of a₀ ^ (-(m + 1)) := by
  change changeHom α a₀ (↑(FreeGroupIntegerKernel.kernelEquiv (Other α a₀)
    (FreeGroup.of (m, a)))) = _
  rw [FreeGroupIntegerKernel.kernelEquiv_of]
  simp only [map_mul, map_inv, map_zpow, FreeGroupIntegerKernel.stable,
    changeHom, FreeGroup.lift_apply_of]
  group

end Submission.FreeGroupAugmentationKernel
