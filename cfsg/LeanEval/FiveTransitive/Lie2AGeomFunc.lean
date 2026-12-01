module

public import LeanEval.FiveTransitive.Lie2AGeomRad
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- `z` acts as the root element with parameter `c`. -/
@[expose] def Zpar (σ : K ≃+* K) (e : Fin n → K) (z : SUid σ n) (c : K) : Prop :=
  ∀ v, z • v = v + (c * herm σ e v) • e

theorem Zpar_one : Zpar σ e 1 0 := fun v => by simp

theorem Zpar_fix (he : herm σ e e = 0) {z : SUid σ n} {c : K} (h : Zpar σ e z c) : z • e = e := by
  rw [h, he]; simp

theorem Zpar_mul (he : herm σ e e = 0) {z1 z2 : SUid σ n} {c1 c2 : K} (h1 : Zpar σ e z1 c1)
    (h2 : Zpar σ e z2 c2) : Zpar σ e (z1 * z2) (c1 + c2) := fun v => by
  rw [mul_smul, h2, smul_add, smul_comm z1 (c2 * herm σ e v) e, Zpar_fix he h1, h1]
  module

theorem Zpar_inv (he : herm σ e e = 0) {z : SUid σ n} {c : K} (h : Zpar σ e z c) :
    Zpar σ e z⁻¹ (-c) := fun v => by
  have he1 := Zpar_fix he h
  have hv : herm σ e (z⁻¹ • v) = herm σ e v := by
    rw [← herm_smul_smul σ z e (z⁻¹ • v), he1, smul_inv_smul]
  have := h (z⁻¹ • v)
  rw [smul_inv_smul, hv] at this
  have h2 : z⁻¹ • v = v - (c * herm σ e v) • e := eq_sub_of_add_eq this.symm
  rw [h2]; module

theorem Zpar_unique (he0 : e ≠ 0) {z : SUid σ n} {c c' : K} (hc : Zpar σ e z c)
    (hc' : Zpar σ e z c') {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) : c = c' := by
  have h := (hc v0).symm.trans (hc' v0)
  rw [hv0, mul_one, mul_one] at h
  have h2 : (c - c') • e = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h)
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 he0

theorem Zpar_ext {z z' : SUid σ n} {c : K} (hc : Zpar σ e z c)
    (hc' : Zpar σ e z' c) : z = z' := by
  apply ext_smul
  intro v
  rw [hc, hc']

/-- The parameters of the elements of a subgroup `Z0` of the root group. -/
@[expose] def paramGroup (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) (Z0 : Subgroup (SUid σ n)) :
    AddSubgroup K where
  carrier := {c | c + σ c = 0 ∧ ∃ z ∈ Z0, Zpar σ e z c}
  zero_mem' := ⟨by simp, 1, Z0.one_mem, Zpar_one⟩
  add_mem' := by
    rintro c1 c2 ⟨t1, z1, hz1, h1⟩ ⟨t2, z2, hz2, h2⟩
    exact ⟨by rw [map_add]; linear_combination t1 + t2, z1 * z2, Z0.mul_mem hz1 hz2,
      Zpar_mul he h1 h2⟩
  neg_mem' := by
    rintro c ⟨t, z, hz, h⟩
    exact ⟨by rw [map_neg]; linear_combination -t, z⁻¹, Z0.inv_mem hz, Zpar_inv he h⟩

/-- A proper subgroup `Z0` of the root group is cut out by an `F_p`-functional on the parameters. -/
theorem exists_functional (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) {p : ℕ} [Fact p.Prime]
    [CharP K p] {Z0 : Subgroup (SUid σ n)} (hZ0 : Z0 ≤ Zg σ e he) (hne : Z0 ≠ Zg σ e he) :
    ∃ f : K →+ ZMod p, (∃ c, c + σ c = 0 ∧ f c ≠ 0) ∧
      ∀ c ∈ paramGroup hσ he Z0, f c = 0 := by
  obtain ⟨t, ht, htn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hZ0 hne)
  obtain ⟨c, hc, hct⟩ := mem_Zg.mp ht
  have hcn : c ∉ paramGroup hσ he Z0 := by
    rintro ⟨-, z, hz, hzc⟩
    exact htn (Zpar_ext hzc hct ▸ hz)
  haveI : Module (ZMod p) K := AddCommGroup.zmodModule (fun x => by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul])
  have hcn' : c ∉ AddSubgroup.toZModSubmodule p (paramGroup hσ he Z0) :=
    fun h => hcn ((AddSubgroup.mem_toZModSubmodule p).mp h)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hcn' inferInstance
  refine ⟨f.toAddMonoidHom, ⟨c, hc, hf⟩, fun c' hc' => ?_⟩
  have : f c' ∈ Submodule.map f (AddSubgroup.toZModSubmodule p (paramGroup hσ he Z0)) :=
    Submodule.mem_map_of_mem ((AddSubgroup.mem_toZModSubmodule p).mpr hc')
  rw [hmap] at this
  exact this

end CFSG.Applications.LeanEval.FiveTransitive
