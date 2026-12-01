module

public import LeanEval.FiveTransitive.LieBOddW
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import LeanEval.FiveTransitive.SiegelClass

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {m : ℕ}

/-- The ambient index type `Fin (m+2) ⊕ Fin (m+2) ⊕ Unit`. -/
abbrev IV (m : ℕ) := Fin (m + 2) ⊕ Fin (m + 2) ⊕ Unit

/-- `V2 K W → K^{IV}`: coordinates `e_0, e_1, f_0, f_1` and the rest. -/
@[expose] def PhiFun (x : V2 K (WW K m)) : IV m → K :=
  Sum.elim (Fin.cons (x.1 0) (Fin.cons (x.1 1) (fun j : Fin m => x.2.1 (Sum.inl j))) : Fin (m + 2) → K)
    (Sum.elim (Fin.cons (x.2.2 0) (Fin.cons (x.2.2 1) (fun j : Fin m => x.2.1 (Sum.inr (Sum.inl j)))) :
      Fin (m + 2) → K) (fun _ => x.2.1 (Sum.inr (Sum.inr ()))))

/-- The inverse coordinates. -/
@[expose] def PsiFun (v : IV m → K) : V2 K (WW K m) :=
  (![v (Sum.inl 0), v (Sum.inl 1)],
   fun y => Sum.elim (fun j : Fin m => v (Sum.inl j.succ.succ))
     (Sum.elim (fun j : Fin m => v (Sum.inr (Sum.inl j.succ.succ))) (fun _ => v (Sum.inr (Sum.inr ())))) y,
   ![v (Sum.inr (Sum.inl 0)), v (Sum.inr (Sum.inl 1))])

theorem PsiFun_PhiFun (x : V2 K (WW K m)) : PsiFun (PhiFun x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [PsiFun, PhiFun]
  · funext y; rcases y with j | j | u <;> simp [PsiFun, PhiFun]
  · funext i; fin_cases i <;> simp [PsiFun, PhiFun]

theorem PhiFun_PsiFun (v : IV m → K) : PhiFun (PsiFun v) = v := by
  funext x
  rcases x with i | i | u
  · induction i using Fin.cases with
    | zero => simp [PsiFun, PhiFun]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiFun, PhiFun]
      | succ j => simp [PsiFun, PhiFun]
  · induction i using Fin.cases with
    | zero => simp [PsiFun, PhiFun]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiFun, PhiFun]
      | succ j => simp [PsiFun, PhiFun]
  · cases u; simp [PsiFun, PhiFun]

theorem PhiFun_apply_inl_zero (x : V2 K (WW K m)) : PhiFun x (Sum.inl 0) = x.1 0 := by simp [PhiFun]
theorem PhiFun_apply_inl_one (x : V2 K (WW K m)) : PhiFun x (Sum.inl 1) = x.1 1 := by simp [PhiFun]
theorem PhiFun_apply_inl_succ (x : V2 K (WW K m)) (j : Fin m) :
    PhiFun x (Sum.inl j.succ.succ) = x.2.1 (Sum.inl j) := by simp [PhiFun]
theorem PhiFun_apply_inr_zero (x : V2 K (WW K m)) : PhiFun x (Sum.inr (Sum.inl 0)) = x.2.2 0 := by
  simp [PhiFun]
theorem PhiFun_apply_inr_one (x : V2 K (WW K m)) : PhiFun x (Sum.inr (Sum.inl 1)) = x.2.2 1 := by
  simp [PhiFun]
theorem PhiFun_apply_inr_succ (x : V2 K (WW K m)) (j : Fin m) :
    PhiFun x (Sum.inr (Sum.inl j.succ.succ)) = x.2.1 (Sum.inr (Sum.inl j)) := by simp [PhiFun]
theorem PhiFun_apply_z (x : V2 K (WW K m)) :
    PhiFun x (Sum.inr (Sum.inr ())) = x.2.1 (Sum.inr (Sum.inr ())) := by simp [PhiFun]

/-- The linear identification `V2 K W ≃ K^{IV}`. -/
@[expose] noncomputable def PhiEquiv : V2 K (WW K m) ≃ₗ[K] (IV m → K) where
  toFun := PhiFun
  invFun := PsiFun
  left_inv := PsiFun_PhiFun
  right_inv := PhiFun_PsiFun
  map_add' x y := by
    funext i
    rcases i with i | i | u
    · induction i using Fin.cases with
      | zero => simp [PhiFun]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiFun]
        | succ j => simp [PhiFun]
    · induction i using Fin.cases with
      | zero => simp [PhiFun]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiFun]
        | succ j => simp [PhiFun]
    · cases u; simp [PhiFun]
  map_smul' c x := by
    funext i
    rcases i with i | i | u
    · induction i using Fin.cases with
      | zero => simp [PhiFun]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiFun]
        | succ j => simp [PhiFun]
    · induction i using Fin.cases with
      | zero => simp [PhiFun]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiFun]
        | succ j => simp [PhiFun]
    · cases u; simp [PhiFun]

theorem PhiEquiv_apply (x : V2 K (WW K m)) : PhiEquiv x = PhiFun x := rfl

theorem quadOdd_PhiEquiv (x : V2 K (WW K m)) :
    quadOdd (m + 2) K (PhiEquiv x) = Qv (quadOdd m K) x := by
  rw [quadOdd_apply, Qv, quadOdd_apply, PhiEquiv_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, PhiFun_apply_inl_zero, PhiFun_apply_inl_one, PhiFun_apply_inr_zero,
    PhiFun_apply_inr_one, PhiFun_apply_inl_succ, PhiFun_apply_inr_succ, PhiFun_apply_z]
  ring

/-- Conjugation by `PhiEquiv`. -/
@[expose] noncomputable def Lam0 : (V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) →* ((IV m → K) ≃ₗ[K] (IV m → K)) where
  toFun A := PhiEquiv.symm.trans (A.trans PhiEquiv)
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp

/-- `(V ≃ₗ V) ≃* GL`. -/
@[expose] noncomputable def Xi : ((IV m → K) ≃ₗ[K] (IV m → K)) ≃* GL (IV m) K :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (IV m → K))).symm

theorem Xi_mulVec (g : (IV m → K) ≃ₗ[K] (IV m → K)) (v : IV m → K) :
    ((Xi g : GL (IV m) K) : Matrix (IV m) (IV m) K) *ᵥ v = g v := by
  have h := Matrix.GeneralLinearGroup.toLin_apply (Xi g) v
  have h2 : Matrix.GeneralLinearGroup.toLin (Xi g) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (IV m → K)).symm g := by
    simp [Xi]
  rw [h2] at h
  exact h.symm.trans rfl

/-- The embedding `Λ : (V2 ≃ₗ V2) →* GL`. -/
@[expose] noncomputable def Lam : (V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) →* GL (IV m) K :=
  (Xi (K := K) (m := m)).toMonoidHom.comp Lam0

theorem Lam_mulVec (A : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) (v : IV m → K) :
    ((Lam A : GL (IV m) K) : Matrix (IV m) (IV m) K) *ᵥ v = PhiEquiv (A (PhiEquiv.symm v)) := by
  show ((Xi (Lam0 A) : GL (IV m) K) : Matrix (IV m) (IV m) K) *ᵥ v = _
  rw [Xi_mulVec]
  rfl

theorem Lam_injective : Function.Injective (Lam : (V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)) →* GL (IV m) K) := by
  intro A B h
  apply LinearEquiv.ext
  intro x
  have h1 := Lam_mulVec A (PhiEquiv x)
  have h2 := Lam_mulVec B (PhiEquiv x)
  have h3 : PhiEquiv (A (PhiEquiv.symm (PhiEquiv x))) = PhiEquiv (B (PhiEquiv.symm (PhiEquiv x))) := by
    rw [← h1, ← h2, h]
  simp only [LinearEquiv.symm_apply_apply] at h3
  exact PhiEquiv.injective h3

theorem Lam_mem_isoSub {A : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)} (hA : A ∈ isoV2 (quadOdd m K)) :
    Lam A ∈ Siegel.isoSub (quadOdd (m + 2) K) := by
  intro v
  rw [Lam_mulVec, quadOdd_PhiEquiv, hA, ← quadOdd_PhiEquiv, LinearEquiv.apply_symm_apply]

theorem Lam_mem_omega {A : V2 K (WW K m) ≃ₗ[K] V2 K (WW K m)}
    (hA : A ∈ ⁅isoV2 (quadOdd m K), isoV2 (quadOdd m K)⁆) :
    Lam A ∈ CFSG.Open.StatedOmega (ι := IV m) (K := K) (CFSG.Open.StatedQuadOdd (m + 2) K) := by
  have hcoe : ⇑(quadOdd (m + 2) K) = CFSG.Open.StatedQuadOdd (m + 2) K := coe_quadOdd (m + 2) K
  rw [← hcoe, Siegel.statedOmega_eq]
  have h1 : (⁅isoV2 (quadOdd m K), isoV2 (quadOdd m K)⁆).map (Lam : _ →* GL (IV m) K) ≤
      ⁅Siegel.isoSub (quadOdd (m + 2) K), Siegel.isoSub (quadOdd (m + 2) K)⁆ := by
    rw [Subgroup.map_commutator]
    apply Subgroup.commutator_mono <;>
    · rintro _ ⟨B, hB, rfl⟩
      exact Lam_mem_isoSub hB
  exact h1 ⟨A, hA, rfl⟩

end CFSG.Applications.LeanEval.FiveTransitive.BV
