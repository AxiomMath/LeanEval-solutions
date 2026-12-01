module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Pi

set_option maxSynthPendingDepth 3

/-!
# Elementary facts on finite `ℚ`-rank of abelian groups
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.QR

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

theorem finite_of_injective (f : M →+ N) (hf : Function.Injective f)
    (h : Module.Finite ℚ (ℚ ⊗[ℤ] N)) : Module.Finite ℚ (ℚ ⊗[ℤ] M) := by
  have hflat : Module.Flat ℤ ℚ := inferInstance
  have := Module.Flat.lTensor_preserves_injective_linearMap (R := ℤ) (M := ℚ) f.toIntLinearMap hf
  have hinj : Function.Injective (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ f.toIntLinearMap) := this
  exact Module.Finite.of_injective _ hinj

theorem finite_of_surjective (f : M →+ N) (hf : Function.Surjective f)
    (h : Module.Finite ℚ (ℚ ⊗[ℤ] M)) : Module.Finite ℚ (ℚ ⊗[ℤ] N) := by
  have hs : Function.Surjective (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ f.toIntLinearMap) :=
    LinearMap.lTensor_surjective ℚ hf
  exact Module.Finite.of_surjective _ hs


theorem not_finite_of_injective_pi
    (h : ∀ m : ℕ, ∃ φ : (Fin m → ℤ) →+ N, Function.Injective φ) :
    ¬ Module.Finite ℚ (ℚ ⊗[ℤ] N) := by
  intro hfin
  obtain ⟨φ, hφ⟩ := h (Module.finrank ℚ (ℚ ⊗[ℤ] N) + 1)
  have hinj : Function.Injective
      (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ φ.toIntLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap (R := ℤ) (M := ℚ) φ.toIntLinearMap hφ
  let e : ℚ ⊗[ℤ] (Fin (Module.finrank ℚ (ℚ ⊗[ℤ] N) + 1) → ℤ) ≃ₗ[ℚ]
      (Fin (Module.finrank ℚ (ℚ ⊗[ℤ] N) + 1) → ℚ) :=
    TensorProduct.piScalarRight ℤ ℚ ℚ _
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [e.finrank_eq] at h1
  simp at h1

theorem finite_of_torsion (h : ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    Module.Finite ℚ (ℚ ⊗[ℤ] M) := by
  have : Subsingleton (ℚ ⊗[ℤ] M) := by
    refine ⟨fun x y => ?_⟩
    suffices ∀ z : ℚ ⊗[ℤ] M, z = 0 by rw [this x, this y]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul q x =>
      obtain ⟨n, hn, hx⟩ := h x
      have : q ⊗ₜ[ℤ] x = (q / n) ⊗ₜ[ℤ] (n • x) := by
        rw [← TensorProduct.smul_tmul]
        have : n • (q / n) = q := by
          rw [nsmul_eq_mul]; field_simp
        rw [this]
      rw [this, hx]; simp
    | add x y hx hy => rw [hx, hy, add_zero]
  infer_instance

/-- Finite `ℚ`-rank passes to a quotient of the form `H/T` when `G → H` is onto and maps `S` into
`T`. -/
theorem finite_quotient_of_surjective {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Surjective f) (S : Subgroup G) (T : Subgroup H) (hST : ∀ s ∈ S, f s ∈ T)
    (h : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (G ⧸ S))) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (H ⧸ T)) := by
  have hle : S ≤ Subgroup.comap f T := fun s hs => hST s hs
  let g : G ⧸ S →* H ⧸ T := QuotientGroup.map S T f hle
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact finite_of_surjective (MonoidHom.toAdditive g) hg h

/-- Finite `ℚ`-rank passes to subgroups. -/
theorem finite_of_injective_group {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Injective f) (h : Module.Finite ℚ (ℚ ⊗[ℤ] Additive H)) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive G) :=
  finite_of_injective (MonoidHom.toAdditive f) hf h

theorem tmul_smul_rat {V : Type*} [AddCommGroup V] [Module ℚ V] (q r : ℚ) (w : V) :
    q ⊗ₜ[ℤ] (r • w) = (q * r) • ((1 : ℚ) ⊗ₜ[ℤ] w) := by
  have hden : (r.den : ℤ) • (r • w) = r.num • w := by
    have : ((r.den : ℤ) : ℚ) * r = r.num := by
      have := Rat.mul_den_eq_num r
      exact_mod_cast (by rw [mul_comm]; exact this)
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, this]
  have h1 : q = (r.den : ℤ) • (q / r.den) := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    have : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    simp [smul_eq_mul]; field_simp
  calc q ⊗ₜ[ℤ] (r • w) = ((r.den : ℤ) • (q / r.den)) ⊗ₜ[ℤ] (r • w) := by rw [← h1]
    _ = (q / r.den) ⊗ₜ[ℤ] ((r.den : ℤ) • (r • w)) := TensorProduct.smul_tmul _ _ _
    _ = (q / r.den) ⊗ₜ[ℤ] (r.num • w) := by rw [hden]
    _ = (r.num • (q / r.den)) ⊗ₜ[ℤ] w := (TensorProduct.smul_tmul _ _ _).symm
    _ = (q * r) • ((1 : ℚ) ⊗ₜ[ℤ] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      congr 1
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]
      have : (r.num : ℚ) = r * r.den := by
        have := Rat.mul_den_eq_num r; exact_mod_cast this.symm
      rw [this]; field_simp

theorem finite_of_vector_space (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] :
    Module.Finite ℚ (ℚ ⊗[ℤ] V) := by
  let b := Module.finBasis ℚ V
  let g : (Fin (Module.finrank ℚ V) → ℚ) →ₗ[ℚ] ℚ ⊗[ℤ] V :=
    Fintype.linearCombination ℚ (fun j => (1 : ℚ) ⊗ₜ[ℤ] b j)
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    rw [eq_top_iff]
    suffices h : ∀ z : ℚ ⊗[ℤ] V, z ∈ g.range from fun z _ => h z
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul q v =>
      have hv : v = ∑ j, (b.repr v j) • b j := (b.sum_repr v).symm
      rw [hv, TensorProduct.tmul_sum]
      refine sum_mem fun j _ => ?_
      rw [tmul_smul_rat]
      exact ⟨Pi.single j (q * b.repr v j), by simp [g]⟩
  exact Module.Finite.of_surjective g hg

end KLOS.Link.QR

end
