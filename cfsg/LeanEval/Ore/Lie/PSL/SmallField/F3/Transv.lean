module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm
public import LeanEval.Ore.Lie.PSL.SourourVec
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Quad

/-!
# Transvections are commutators in `SL_m(K)`, `m ≥ 3`, over every field (Steinberg)

`[1 + v⊗f, 1 + q⊗w] = 1 + f(q) v⊗w` when `f v = w q = w v = 0`.  No condition on `|K|`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K]

theorem steinberg_comm {m : ℕ} (v f q w : Fin m → K) (hfv : f ⬝ᵥ v = 0) (hwq : w ⬝ᵥ q = 0)
    (hwv : w ⬝ᵥ v = 0) (hfq : f ⬝ᵥ q = 1) :
    (1 + vecMulVec v f) * (1 + vecMulVec q w) * (1 - vecMulVec v f) * (1 - vecMulVec q w)
      = 1 + vecMulVec v w := by
  have haa : vecMulVec v f * vecMulVec v f = 0 := by rw [vecMulVec_mul_vecMulVec, hfv]; simp
  have hbb : vecMulVec q w * vecMulVec q w = 0 := by rw [vecMulVec_mul_vecMulVec, hwq]; simp
  have hab : vecMulVec v f * vecMulVec q w = vecMulVec v w := by
    rw [vecMulVec_mul_vecMulVec, hfq]; simp
  have hba : vecMulVec q w * vecMulVec v f = 0 := by rw [vecMulVec_mul_vecMulVec, hwv]; simp
  set a := vecMulVec v f
  set b := vecMulVec q w
  have haa' : ∀ z : Matrix (Fin m) (Fin m) K, a * (a * z) = 0 := fun z => by rw [← mul_assoc, haa, zero_mul]
  have hbb' : ∀ z : Matrix (Fin m) (Fin m) K, b * (b * z) = 0 := fun z => by rw [← mul_assoc, hbb, zero_mul]
  have hba' : ∀ z : Matrix (Fin m) (Fin m) K, b * (a * z) = 0 := fun z => by rw [← mul_assoc, hba, zero_mul]
  rw [← hab]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, haa, hbb, hba, haa', hbb', hba',
    mul_zero, zero_mul]
  abel

theorem lin_eq_dot {m : ℕ} (f : (Fin m → K) →ₗ[K] K) (z : Fin m → K) :
    f z = (fun i => f (Pi.single i 1)) ⬝ᵥ z := by
  conv_lhs => rw [show z = ∑ i, z i • (Pi.single i (1 : K) : Fin m → K) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [dotProduct, mul_comm]

theorem transvection_comm_any {m : ℕ} (hm : 3 ≤ m) (A : Matrix.SpecialLinearGroup (Fin m) K)
    (htv : (((A : Matrix (Fin m) (Fin m) K) - 1).rank = 1)) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin m) K, A = x * y * x⁻¹ * y⁻¹ := by
  classical
  obtain ⟨v, w, hv, hw, hM⟩ := exists_vecMulVec_of_rank_eq_one htv
  have hA : (A : Matrix (Fin m) (Fin m) K) = 1 + vecMulVec v w := by rw [← hM]; simp
  have hwv : w ⬝ᵥ v = 0 := by
    have := A.2
    rw [hA, det_one_add_vecMulVec] at this
    simpa using this
  -- q ∈ ker w, q ∉ K v
  have hsurj : Function.Surjective (rhoLin w) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    intro t
    refine ⟨Pi.single i (t * (w i)⁻¹), ?_⟩
    rw [rhoLin_apply, dotProduct_single]
    simp only [Pi.zero_apply] at hi
    field_simp
  have hrange : LinearMap.range (rhoLin w) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker : Module.finrank K (LinearMap.ker (rhoLin w)) = m - 1 := by
    have := LinearMap.finrank_range_add_finrank_ker (rhoLin w)
    rw [hrange, finrank_top, Module.finrank_fin_fun] at this
    simp at this
    omega
  have hq : ∃ q : Fin m → K, w ⬝ᵥ q = 0 ∧ q ∉ Submodule.span K {v} := by
    by_contra hcon
    push Not at hcon
    have hle : LinearMap.ker (rhoLin w) ≤ Submodule.span K {v} := by
      intro q hq
      exact hcon q (by simpa [rhoLin_apply] using hq)
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank K (Submodule.span K {v}) ≤ 1 := by
      have := finrank_span_finset_le_card (R := K) ({v} : Finset (Fin m → K))
      rw [Set.finrank, Finset.coe_singleton, Finset.card_singleton] at this
      exact this
    omega
  obtain ⟨q, hwq, hqv⟩ := hq
  have hli : LinearIndependent K ![v, q] := by
    refine pair_li_of_not_eigen hv fun a ha => hqv ?_
    rw [ha]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨f, hf1, hf2⟩ := exists_dual_two v q hli 0 1
  set fv : Fin m → K := fun i => f (Pi.single i 1) with hfv
  have hfv_v : fv ⬝ᵥ v = 0 := by rw [← lin_eq_dot]; exact hf1
  have hfv_q : fv ⬝ᵥ q = 1 := by rw [← lin_eq_dot]; exact hf2
  have hxd : (1 + vecMulVec v fv).det = 1 := by rw [det_one_add_vecMulVec, hfv_v]; simp
  have hyd : (1 + vecMulVec q w).det = 1 := by rw [det_one_add_vecMulVec, hwq]; simp
  let x : Matrix.SpecialLinearGroup (Fin m) K := ⟨1 + vecMulVec v fv, hxd⟩
  let y : Matrix.SpecialLinearGroup (Fin m) K := ⟨1 + vecMulVec q w, hyd⟩
  refine ⟨x, y, ?_⟩
  have hxd' : (1 - vecMulVec v fv).det = 1 := by
    have : (1 - vecMulVec v fv) = 1 + vecMulVec (-v) fv := by
      ext i j; simp [vecMulVec_apply, sub_eq_add_neg]
    rw [this, det_one_add_vecMulVec]; simp [dotProduct_neg, hfv_v]
  have hyd' : (1 - vecMulVec q w).det = 1 := by
    have : (1 - vecMulVec q w) = 1 + vecMulVec (-q) w := by
      ext i j; simp [vecMulVec_apply, sub_eq_add_neg]
    rw [this, det_one_add_vecMulVec]; simp [hwq]
  let x' : Matrix.SpecialLinearGroup (Fin m) K := ⟨1 - vecMulVec v fv, hxd'⟩
  let y' : Matrix.SpecialLinearGroup (Fin m) K := ⟨1 - vecMulVec q w, hyd'⟩
  have haa : vecMulVec v fv * vecMulVec v fv = 0 := by rw [vecMulVec_mul_vecMulVec, hfv_v]; simp
  have hbb : vecMulVec q w * vecMulVec q w = 0 := by rw [vecMulVec_mul_vecMulVec, hwq]; simp
  have hxx : x * x' = 1 := by
    apply Subtype.ext
    show (1 + vecMulVec v fv) * (1 - vecMulVec v fv) = 1
    calc (1 + vecMulVec v fv) * (1 - vecMulVec v fv)
        = 1 - vecMulVec v fv * vecMulVec v fv := by noncomm_ring
      _ = 1 := by rw [haa, sub_zero]
  have hyy : y * y' = 1 := by
    apply Subtype.ext
    show (1 + vecMulVec q w) * (1 - vecMulVec q w) = 1
    calc (1 + vecMulVec q w) * (1 - vecMulVec q w)
        = 1 - vecMulVec q w * vecMulVec q w := by noncomm_ring
      _ = 1 := by rw [hbb, sub_zero]
  rw [inv_eq_of_mul_eq_one_right hxx, inv_eq_of_mul_eq_one_right hyy]
  apply Subtype.ext
  show (A : Matrix (Fin m) (Fin m) K) = (1 + vecMulVec v fv) * (1 + vecMulVec q w) *
    (1 - vecMulVec v fv) * (1 - vecMulVec q w)
  rw [steinberg_comm v fv q w hfv_v hwq hwv hfv_q, hA]

end CFSG.LeanEval.Ore
