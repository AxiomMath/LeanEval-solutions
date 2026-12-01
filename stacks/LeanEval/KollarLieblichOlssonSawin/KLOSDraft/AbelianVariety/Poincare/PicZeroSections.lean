module

public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Converse
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Mathlib.AlgebraicGeometry.Properties

set_option maxSynthPendingDepth 3

/-!
# C-c.1: a nonzero section of `L` and one of its inverse make `L` trivial

On a reduced irreducible scheme `Y` whose ring of global functions is a field, if `L ⊗ N ≅ 𝒪` for
invertible `L, N` and both have nonzero global sections then `𝒪 ≅ L`
(`nonempty_iso_unit_of_sections`): the pairing of the sections is a nonzero, hence invertible,
global function, so the section of `L` is nowhere vanishing (Tag 01CY).
-/

@[expose] public noncomputable section

open TensorProduct CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace KLOS.AV.PicZero

open IsLocalRing in
theorem isUnit_pairing_of_notMem {R : Type u} [CommRing R] [IsLocalRing R] {M P : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (Θ : M ⊗[R] P ≃ₗ[R] R) (a : M) (b : P) (ha : a ∉ maximalIdeal R • (⊤ : Submodule R M))
    (hb : b ∉ maximalIdeal R • (⊤ : Submodule R P)) [Module.Invertible R M] :
    IsUnit (Θ (a ⊗ₜ b)) := by
  haveI : Module.Invertible R P := Module.Invertible.right Θ
  have hM := Stacks.SheafOfModules.Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top a ha
  have hP := Stacks.SheafOfModules.Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top b hb
  have hspan : ∀ x : M ⊗[R] P, ∃ r : R, x = r • (a ⊗ₜ[R] b) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul m p =>
      obtain ⟨c, rfl⟩ := hM.surjective m
      obtain ⟨d, rfl⟩ := hP.surjective p
      exact ⟨c * d, by rw [TensorProduct.smul_tmul_smul, mul_smul]⟩
    | add x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r + s, by rw [add_smul]⟩
  obtain ⟨r, hr⟩ := hspan (Θ.symm 1)
  have : r * Θ (a ⊗ₜ b) = 1 := by
    have := congrArg Θ hr
    simpa using this.symm
  exact IsUnit.of_mul_eq_one_right _ this

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  {L N : SheafOfModules.{u} (structureSheafRing X)}
  (ψ : (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X))

/-- Near a trivializing pair `(s₀, b)`, every section of `L` is its pairing with `b` times `s₀`,
read on germs. -/
theorem grpGerm_eq_smul_of_tensorPairing_eq_one {U : Opens X.carrier}
    {s₀ : ToType (L.val.obj (op U))} {b : ToType (N.val.obj (op U))}
    (hsb : tensorPairing ψ U s₀ b = unitSection X U) (σ : ToType (L.val.obj (op U)))
    (z : X.carrier) (hz : z ∈ U) :
    grpGerm X L.val z U hz σ =
      ringGerm X z U hz (tensorPairing ψ U σ b) • grpGerm X L.val z U hz s₀ := by
  obtain ⟨a, ha⟩ := (bijective_smul_grpGerm_of_tensorPairing_eq_one hsb z hz).surjective
    (grpGerm X L.val z U hz σ)
  have h1 := stalkPairing_germ ψ z U hz s₀ b
  have h2 := stalkPairing_germ ψ z U hz σ b
  have h3 : a = ringGerm X z U hz (tensorPairing ψ U σ b) := by
    rw [← h2, ← ha]
    show a = stalkPairing ψ z ((a • grpGerm X L.val z U hz s₀) ⊗ₜ grpGerm X N.val z U hz b)
    have h4 : ringGerm X z U hz (unitSection X U) = 1 := map_one _
    rw [← TensorProduct.smul_tmul', map_smul, h1, hsb, h4, smul_eq_mul, mul_one]
  rw [← h3]
  exact ha.symm


open IsLocalRing in
theorem ringGerm_tensorPairing_mem_maximalIdeal {U : Opens X.carrier}
    (σ : ToType (L.val.obj (op U))) (b : ToType (N.val.obj (op U))) (z : X.carrier) (hz : z ∈ U)
    (h : grpGerm X L.val z U hz σ ∈ maximalIdeal (ringStalk X z) •
      (⊤ : Submodule (ringStalk X z) (grpStalk X L.val z))) :
    ringGerm X z U hz (tensorPairing ψ U σ b) ∈ maximalIdeal (ringStalk X z) := by
  rw [← stalkPairing_germ ψ z U hz σ b]
  have key : ∀ x ∈ maximalIdeal (ringStalk X z) •
      (⊤ : Submodule (ringStalk X z) (grpStalk X L.val z)),
      stalkPairing ψ z (x ⊗ₜ[ringStalk X z] grpGerm X N.val z U hz b) ∈
        maximalIdeal (ringStalk X z) := by
    intro x hx
    induction hx using Submodule.smul_induction_on' with
    | smul r hr n _ =>
      rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    | add x _ y _ hx hy =>
      rw [TensorProduct.add_tmul, map_add]
      exact add_mem hx hy
  exact key _ h

theorem exists_mem_nonvanishingLocus_aux {Y : Scheme.{u}} [IsReduced Y] {L N : SheafOfModules.{u} (structureSheafRing (Y.toRingedSpace : RingedSpace.{u, u}))}
    (ψ : (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing Y.toRingedSpace))
    (s : L.sections) (hne : ∀ x : Y.toRingedSpace.carrier, x ∉ nonvanishingLocus (X := Y.toRingedSpace) L s) :
    s.eval (op (⊤ : Opens Y.toRingedSpace.carrier)) = 0 := by
  refine TopCat.Presheaf.section_ext ((_root_.SheafOfModules.toSheaf _).obj L) ⊤ _ 0 ?_
  intro y hy
  obtain ⟨U, hyU, s₀, b, hsb⟩ := exists_tensorPairing_eq_one_nhds ψ y
  have hgerm := grpGerm_eq_smul_of_tensorPairing_eq_one ψ hsb (s.eval (op U)) y hyU
  have hc : tensorPairing ψ U (s.eval (op U)) b = 0 := by
    refine eq_zero_of_basicOpen_eq_bot (X := Y) (U := U) _ ?_
    refine eq_bot_iff.mpr fun z hz => ?_
    have hzU : z ∈ U := Y.basicOpen_le _ hz
    have hunit := (Y.mem_basicOpen _ z hzU).mp hz
    have hmem := ringGerm_tensorPairing_mem_maximalIdeal ψ (s.eval (op U)) b z hzU (by
      rw [grpGerm_eval]
      exact Classical.not_not.mp (hne z))
    exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) hmem
  have h0 : ringGerm Y.toRingedSpace y U hyU (tensorPairing ψ U (s.eval (op U)) b) = 0 := by
    rw [hc]; exact map_zero _
  rw [h0, zero_smul] at hgerm
  rw [grpGerm_eval] at hgerm
  exact hgerm.trans (map_zero (grpGerm Y.toRingedSpace L.val y ⊤ hy)).symm


theorem tensorPairing_smul_right {W : Opens X.carrier} (a : ToType (L.val.obj (op W)))
    (c : ToType (X.presheaf.obj (op W))) (b : ToType (N.val.obj (op W))) :
    tensorPairing ψ W a (c • b) = c • tensorPairing ψ W a b := by
  unfold tensorPairing toTensorSheafSection
  rw [TensorProduct.tmul_smul]
  have h1 := map_smul (((sheafifyUnit X (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op W)).hom) c (a ⊗ₜ[X.presheaf.obj (op W)] b)
  exact (congrArg (ψ.hom.val.app (op W)).hom h1).trans ((ψ.hom.val.app (op W)).hom.map_smul c _)


theorem nonempty_iso_unit_of_sections {Y : Scheme.{u}} [IsReduced Y] [IrreducibleSpace Y]
    (hΓ : IsField (Y.presheaf.obj (op ⊤)))
    {L N : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)}
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L]
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property N]
    (ψ : (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((Y.toRingedSpace)).presheaf,
      ((Y.toRingedSpace)).IsSheaf⟩).obj (L)).obj (N)) ≅
        SheafOfModules.unit (structureSheafRing Y.toRingedSpace))
    (s : L.sections) (t : N.sections)
    (hs : s.eval (op (⊤ : Opens Y.toRingedSpace.carrier)) ≠ 0)
    (ht : t.eval (op (⊤ : Opens Y.toRingedSpace.carrier)) ≠ 0) :
    Nonempty (SheafOfModules.unit (structureSheafRing Y.toRingedSpace) ≅ L) := by
  obtain ⟨M, ⟨ψ'⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := Y.presheaf) (hO := (structureSheafRing Y.toRingedSpace).property) N).mp ‹_›
  have hex1 : ∃ x, x ∈ nonvanishingLocus (X := Y.toRingedSpace) L s := by
    by_contra h
    push Not at h
    exact hs (exists_mem_nonvanishingLocus_aux ψ s h)
  have hex2 : ∃ x, x ∈ nonvanishingLocus (X := Y.toRingedSpace) N t := by
    by_contra h
    push Not at h
    exact ht (exists_mem_nonvanishingLocus_aux ψ' t h)
  obtain ⟨x₁, hx₁⟩ := hex1
  obtain ⟨x₂, hx₂⟩ := hex2
  have hUs := isOpen_nonvanishingLocus (X := Y.toRingedSpace) L s
  have hUt := isOpen_nonvanishingLocus (X := Y.toRingedSpace) N t
  obtain ⟨x, -, hxs, hxt⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) _ _ hUs hUt
    ⟨x₁, trivial, hx₁⟩ ⟨x₂, trivial, hx₂⟩
  set u := tensorPairing ψ ⊤ (s.eval (op ⊤)) (t.eval (op ⊤)) with hu_def
  have hu : IsUnit (ringGerm Y.toRingedSpace x ⊤ trivial u) := by
    haveI := module_invertible_grpGerm ψ x
    rw [← stalkPairing_germ ψ x ⊤ trivial (s.eval (op ⊤)) (t.eval (op ⊤))]
    exact PicZero.isUnit_pairing_of_notMem (stalkPairing ψ x) _ _ hxs hxt
  have hu0 : u ≠ 0 := by
    intro h0
    have : ringGerm Y.toRingedSpace x ⊤ trivial u = 0 := by rw [h0]; exact map_zero _
    rw [this] at hu
    exact not_isUnit_zero hu
  obtain ⟨v, hv⟩ := hΓ.mul_inv_cancel hu0
  have hb : tensorPairing ψ ⊤ (s.eval (op ⊤)) (v • t.eval (op ⊤)) = unitSection Y.toRingedSpace ⊤ := by
    rw [tensorPairing_smul_right]
    have hvu : v * (show ↑(Y.presheaf.obj (op ⊤)) from u) = 1 := by rw [mul_comm]; exact hv
    exact hvu
  have hall : ∀ y : Y.toRingedSpace.carrier, y ∈ nonvanishingLocus (X := Y.toRingedSpace) L s :=
    fun y => (mem_nonvanishingLocus_iff ψ s y).mpr ⟨⊤, trivial, _, hb⟩
  haveI : IsIso (L.unitHomEquiv.symm s) := by
    refine isIso_of_isIso_val_app _ fun A => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_smul_eval_of_le_nonvanishingOpen L s A.unop (fun y _ => hall y)
  exact ⟨asIso (L.unitHomEquiv.symm s)⟩

end KLOS.AV.PicZero
end
