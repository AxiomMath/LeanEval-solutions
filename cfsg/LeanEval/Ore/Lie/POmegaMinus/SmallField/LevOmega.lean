module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Levi
public import LeanEval.Ore.Lie.POmegaMinus.Torus
public import CFSG.Adapters.SpecialLinearPerfect

/-!
# `Lev(s) ∈ Ω⁻` when `det s` is a square (`m ≥ 3`, any finite field)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix CFSG.LeanEval.Ore.Tri

variable {m : ℕ} {K : Type} [Field K]

theorem lev_mul (A B : GL (Fin m) K) : lev (A * B) = lev A * lev B := levHom.map_mul A B

theorem lev_inv (A : GL (Fin m) K) : lev A⁻¹ = (lev A)⁻¹ := levHom.map_inv A

/-- `Lev` of the elements of `SL_m` lie in `Ω` (perfectness of `SL_m`). -/
theorem lev_sl_mem_omega (b c : K) (hm : 3 ≤ m) (P : GL (Fin m) K)
    (hP : (P : Matrix (Fin m) (Fin m) K).det = 1) : lev P ∈ OmegaM m K b c := by
  let f : Matrix.SpecialLinearGroup (Fin m) K →* GL (Idx m) K :=
    levHom.comp (Matrix.SpecialLinearGroup.toGL)
  have hperf := CFSG.ClassicalModels.specialLinear_isPerfect_of_three_le (K := K) hm
  have hle : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin m) K)) ≤
      (OmegaM m K b c).comap f := by
    rw [← hperf.commutator_eq_top]
    refine Subgroup.closure_le _ |>.2 ?_
    rintro _ ⟨x, -, y, -, rfl⟩
    show f (x * y * x⁻¹ * y⁻¹) ∈ OmegaM m K b c
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, omega_eq]
    exact Subgroup.commutator_mem_commutator (lev_mem_iso b c _) (lev_mem_iso b c _)
  let Pm : Matrix.SpecialLinearGroup (Fin m) K := ⟨(P : Matrix (Fin m) (Fin m) K), hP⟩
  have h1 : Pm ∈ (OmegaM m K b c).comap f := hle (Subgroup.mem_top Pm)
  have h2 : Matrix.SpecialLinearGroup.toGL Pm = P := by
    ext1; rfl
  have h3 : f Pm = lev P := by simp only [f, MonoidHom.comp_apply, h2]; rfl
  rwa [Subgroup.mem_comap, h3] at h1

/-- `diag(u², 1, …, 1) ∈ GL_m`. -/
noncomputable def dsq (hm : 0 < m) (u : Kˣ) : GL (Fin m) K :=
  diagGL (fun i : Fin m => if i = ⟨0, hm⟩ then u * u else 1)

theorem lev_dsq (hm : 0 < m) (u : Kˣ) :
    lev (dsq hm u) = diagGL (fun k : Idx m =>
      daOf (fun i : Fin m => if i = ⟨0, hm⟩ then u else 1) k *
      daOf (fun i : Fin m => if i = ⟨0, hm⟩ then u else 1) k) := by
  ext1
  have hinv : ((dsq hm u)⁻¹ : GL (Fin m) K).val =
      diagonal fun i => ((if i = (⟨0, hm⟩ : Fin m) then (u * u)⁻¹ else 1 : Kˣ) : K) :=
    by unfold dsq; rw [coe_diagGL_inv]; congr 1; funext i; split_ifs <;> simp
  have hv : ((lev (dsq hm u) : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
      levMat ((dsq hm u : GL (Fin m) K) : Matrix _ _ K) (((dsq hm u)⁻¹ : GL (Fin m) K) : Matrix _ _ K)ᵀ := rfl
  rw [hv, hinv]
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [levMat, dsq, coe_diagGL, coe_diagGL_inv, daOf, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.transpose_apply, -Units.val_inv_eq_inv_val] <;>
    first
    | (split_ifs <;> simp_all <;> done)
    | skip

theorem det_dsq (hm : 0 < m) (u : Kˣ) :
    ((dsq hm u : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = (u : K) * u := by
  simp [dsq, coe_diagGL, Matrix.det_diagonal, apply_ite, Finset.prod_ite_eq']

/-- `Lev(s) ∈ Ω` when `det s` is a square (`m ≥ 3`). -/
theorem lev_mem_omega' (b c : K) (hm : 3 ≤ m) (s : GL (Fin m) K)
    (hs : IsSquare ((s : Matrix (Fin m) (Fin m) K).det)) : lev s ∈ OmegaM m K b c := by
  obtain ⟨u, hu⟩ := hs
  have hdet : (s : Matrix (Fin m) (Fin m) K).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 s.isUnit |>.ne_zero
  have hu0 : u ≠ 0 := fun h => hdet (by rw [hu, h, mul_zero])
  have hm0 : 0 < m := by omega
  set d := dsq hm0 (Units.mk0 u hu0) with hd
  have hdd : ((d : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = u * u := det_dsq hm0 _
  have ht : ((s * d⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    rw [Units.val_mul, Matrix.det_mul]
    have : (((d⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K).det = (u * u)⁻¹ := by
      have h1 := congrArg Matrix.det (show ((d⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        (d : Matrix (Fin m) (Fin m) K) = 1 from d.inv_mul)
      rw [Matrix.det_mul, hdd, Matrix.det_one] at h1
      exact eq_inv_of_mul_eq_one_left h1
    rw [this, hu]
    exact mul_inv_cancel₀ (mul_ne_zero hu0 hu0)
  have e : lev s = lev (s * d⁻¹) * lev d := by rw [← lev_mul]; simp
  rw [e]
  refine Subgroup.mul_mem _ (lev_sl_mem_omega b c hm _ ht) ?_
  rw [hd, lev_dsq]
  exact diag_sq_mem_omega b c _

end CFSG.LeanEval.Ore.OmegaMinus
