module

public import LeanEval.FiveTransitive.LieDXSigma
public import LeanEval.FiveTransitive.LieDXPlus
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import LeanEval.FiveTransitive.SiegelClass

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open QuadraticMap Matrix CFSG.LieType.Universal.Spin CFSG.Applications.LeanEval.FiveTransitive.BX
  CFSG.Applications.LeanEval.FiveTransitive.SL2 CFSG.Applications.LeanEval.FiveTransitive

section Generic

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(V ≃ₗ V) ≃* GL`. -/
@[expose] noncomputable def XiG : ((ι → K) ≃ₗ[K] (ι → K)) ≃* GL ι K :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))).symm

theorem XiG_mulVec (g : (ι → K) ≃ₗ[K] (ι → K)) (v : ι → K) :
    ((XiG g : GL ι K) : Matrix ι ι K) *ᵥ v = g v := by
  have h := Matrix.GeneralLinearGroup.toLin_apply (XiG g) v
  have h2 : Matrix.GeneralLinearGroup.toLin (XiG g) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)).symm g := by
    simp [XiG]
  rw [h2] at h
  exact h.symm.trans rfl

/-- The transport `Λ_Φ : (V2 ≃ₗ V2) →* GL`. -/
@[expose] noncomputable def LamG (Φ : V2 K W ≃ₗ[K] (ι → K)) :
    (V2 K W ≃ₗ[K] V2 K W) →* GL ι K where
  toFun A := XiG (Φ.symm.trans (A.trans Φ))
  map_one' := by
    rw [← map_one (XiG (K := K) (ι := ι))]; congr 1; ext v; simp
  map_mul' A B := by
    rw [← map_mul]; congr 1; ext v; simp

theorem LamG_mulVec (Φ : V2 K W ≃ₗ[K] (ι → K)) (A : V2 K W ≃ₗ[K] V2 K W) (v : ι → K) :
    ((LamG Φ A : GL ι K) : Matrix ι ι K) *ᵥ v = Φ (A (Φ.symm v)) := by
  show ((XiG _ : GL ι K) : Matrix ι ι K) *ᵥ v = _
  rw [XiG_mulVec]; rfl

theorem LamG_injective (Φ : V2 K W ≃ₗ[K] (ι → K)) : Function.Injective (LamG Φ) := by
  intro A B h
  apply LinearEquiv.ext
  intro x
  have h1 := LamG_mulVec Φ A (Φ x)
  have h2 := LamG_mulVec Φ B (Φ x)
  have h3 : Φ (A (Φ.symm (Φ x))) = Φ (B (Φ.symm (Φ x))) := by rw [← h1, ← h2, h]
  simp only [LinearEquiv.symm_apply_apply] at h3
  exact Φ.injective h3

theorem LamG_mem_isoSub (Φ : V2 K W ≃ₗ[K] (ι → K)) (QW : QuadraticForm K W)
    (QI : QuadraticForm K (ι → K)) (hΦ : ∀ x, QI (Φ x) = Qv QW x)
    {A : V2 K W ≃ₗ[K] V2 K W} (hA : A ∈ isoV2 QW) : LamG Φ A ∈ Siegel.isoSub QI := by
  intro v
  rw [LamG_mulVec, hΦ, hA, ← hΦ, LinearEquiv.apply_symm_apply]

theorem LamG_mem_omega (Φ : V2 K W ≃ₗ[K] (ι → K)) (QW : QuadraticForm K W)
    (QI : QuadraticForm K (ι → K)) (hΦ : ∀ x, QI (Φ x) = Qv QW x)
    {A : V2 K W ≃ₗ[K] V2 K W} (hA : A ∈ ⁅isoV2 QW, isoV2 QW⁆) :
    LamG Φ A ∈ CFSG.Open.StatedOmega (ι := ι) (K := K) ⇑QI := by
  rw [Siegel.statedOmega_eq]
  have h1 : (⁅isoV2 QW, isoV2 QW⁆).map (LamG Φ) ≤ ⁅Siegel.isoSub QI, Siegel.isoSub QI⁆ := by
    rw [Subgroup.map_commutator]
    apply Subgroup.commutator_mono <;>
    · rintro _ ⟨B, hB, rfl⟩
      exact LamG_mem_isoSub Φ QW QI hΦ hB
  exact h1 ⟨A, hA, rfl⟩

end Generic


section Plus

variable {K : Type} [Field K] {k : ℕ}

/-- Ambient index type `Fin (k+2) ⊕ Fin (k+2)`. -/
abbrev IP (k : ℕ) := Fin (k + 2) ⊕ Fin (k + 2)

/-- `V2 K W → K^{IP}`. -/
@[expose] def PhiP (x : V2 K (WP K k)) : IP k → K :=
  Sum.elim (Fin.cons (x.1 0) (Fin.cons (x.1 1) (fun j : Fin k => x.2.1 (Sum.inl j))) : Fin (k + 2) → K)
    (Fin.cons (x.2.2 0) (Fin.cons (x.2.2 1) (fun j : Fin k => x.2.1 (Sum.inr j))) : Fin (k + 2) → K)

/-- The inverse coordinates. -/
@[expose] def PsiP (v : IP k → K) : V2 K (WP K k) :=
  (![v (Sum.inl 0), v (Sum.inl 1)],
   fun y => Sum.elim (fun j : Fin k => v (Sum.inl j.succ.succ)) (fun j : Fin k => v (Sum.inr j.succ.succ)) y,
   ![v (Sum.inr 0), v (Sum.inr 1)])

theorem PsiP_PhiP (x : V2 K (WP K k)) : PsiP (PhiP x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [PsiP, PhiP]
  · funext y; rcases y with j | j <;> simp [PsiP, PhiP]
  · funext i; fin_cases i <;> simp [PsiP, PhiP]

theorem PhiP_PsiP (v : IP k → K) : PhiP (PsiP v) = v := by
  funext x
  rcases x with i | i
  · induction i using Fin.cases with
    | zero => simp [PsiP, PhiP]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiP, PhiP]
      | succ j => simp [PsiP, PhiP]
  · induction i using Fin.cases with
    | zero => simp [PsiP, PhiP]
    | succ i' =>
      induction i' using Fin.cases with
      | zero => simp [PsiP, PhiP]
      | succ j => simp [PsiP, PhiP]

theorem PhiP_apply_inl_zero (x : V2 K (WP K k)) : PhiP x (Sum.inl 0) = x.1 0 := by simp [PhiP]
theorem PhiP_apply_inl_one (x : V2 K (WP K k)) : PhiP x (Sum.inl 1) = x.1 1 := by simp [PhiP]
theorem PhiP_apply_inl_succ (x : V2 K (WP K k)) (j : Fin k) :
    PhiP x (Sum.inl j.succ.succ) = x.2.1 (Sum.inl j) := by simp [PhiP]
theorem PhiP_apply_inr_zero (x : V2 K (WP K k)) : PhiP x (Sum.inr 0) = x.2.2 0 := by simp [PhiP]
theorem PhiP_apply_inr_one (x : V2 K (WP K k)) : PhiP x (Sum.inr 1) = x.2.2 1 := by simp [PhiP]
theorem PhiP_apply_inr_succ (x : V2 K (WP K k)) (j : Fin k) :
    PhiP x (Sum.inr j.succ.succ) = x.2.1 (Sum.inr j) := by simp [PhiP]

/-- The linear identification `V2 K W ≃ K^{IP}`. -/
@[expose] noncomputable def PhiPEquiv : V2 K (WP K k) ≃ₗ[K] (IP k → K) where
  toFun := PhiP
  invFun := PsiP
  left_inv := PsiP_PhiP
  right_inv := PhiP_PsiP
  map_add' x y := by
    funext i
    rcases i with i | i
    · induction i using Fin.cases with
      | zero => simp [PhiP]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiP]
        | succ j => simp [PhiP]
    · induction i using Fin.cases with
      | zero => simp [PhiP]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiP]
        | succ j => simp [PhiP]
  map_smul' c x := by
    funext i
    rcases i with i | i
    · induction i using Fin.cases with
      | zero => simp [PhiP]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiP]
        | succ j => simp [PhiP]
    · induction i using Fin.cases with
      | zero => simp [PhiP]
      | succ i' =>
        induction i' using Fin.cases with
        | zero => simp [PhiP]
        | succ j => simp [PhiP]

theorem PhiPEquiv_apply (x : V2 K (WP K k)) : PhiPEquiv x = PhiP x := rfl

theorem quadPlus_PhiPEquiv (x : V2 K (WP K k)) :
    quadPlus (k + 2) K (PhiPEquiv x) = Qv (quadPlus k K) x := by
  rw [quadPlus_apply, Qv, quadPlus_apply, PhiPEquiv_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, PhiP_apply_inl_zero, PhiP_apply_inl_one, PhiP_apply_inr_zero,
    PhiP_apply_inr_one, PhiP_apply_inl_succ, PhiP_apply_inr_succ]
  ring

end Plus


section PlusLD

variable {K : Type} [Field K] {k : ℕ}

/-- The Levi data for the plus family. -/
@[expose] noncomputable def plusLD (hk : 2 ≤ k) : LeviData (quadPlus k K) (JP k) where
  ψ := psiPl
  ψ_iso := fun j γ w => psiPl_iso j γ w
  irr := fun S hS => by
    by_cases h : S = ⊥
    · exact Or.inl h
    · exact Or.inr (irrPlus S hS hk h)

/-- A hyperbolic pair in `WP K k`, `k ≥ 1`. -/
theorem plus_hyp (hk : 1 ≤ k) :
    ∃ u u' : WP K k, quadPlus k K u = 0 ∧ quadPlus k K u' = 0 ∧ polar (quadPlus k K) u u' = 1 := by
  refine ⟨Pi.single (Sum.inl ⟨0, hk⟩) 1, Pi.single (Sum.inr ⟨0, hk⟩) 1, ?_, ?_, ?_⟩
  · rw [quadPlus_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Pi.single_apply]
  · rw [quadPlus_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Pi.single_apply]
  · rw [polar_quadPlus, Finset.sum_eq_single ⟨0, hk⟩]
    · simp [Pi.single_apply]
    · intro i _ hi
      have : i ≠ ⟨0, hk⟩ := hi
      simp [Pi.single_apply, this]
    · simp

theorem plus_hnd : ∀ w : WP K k, w ≠ 0 → ∃ w', polar (quadPlus k K) w w' ≠ 0 := by
  intro w hw
  by_contra h
  push Not at h
  apply hw
  have hnd := nondegenerate_polarBilin_quadPlus k K
  apply hnd.1 w
  intro w'
  exact h w'

theorem plus_hψ (hk : 2 ≤ k) (j : JP k) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    liftψ (plusLD (K := K) hk) j γ ∈ ⁅isoV2 (quadPlus k K), isoV2 (quadPlus k K)⁆ := by
  obtain ⟨u, u', hu, hu', huu⟩ := plus_hyp (K := K) (k := k) (by omega)
  exact lequiv_quad4_mem_omega (dist4_flags j.2 j.1.2.2.1 j.1.2.2.2) (quadPlus k K)
    (fun v => ∑ l, (if l = j.1.1 ∨ l = j.1.2.1 then 0 else v (Sum.inl l) * v (Sum.inr l)))
    (fun v => quadPlus_split j.2 j.1.2.2.1 j.1.2.2.2 v)
    (fun v v' h => quadPlus_local v v' (fun y h1 h2 h3 h4 => h y (by
      cases hε : j.1.2.2.1 <;> simp_all [prC, duC]) (by
      cases hε : j.1.2.2.2 <;> simp_all [prC, duC]) (by
      cases hε : j.1.2.2.1 <;> simp_all [prC, duC]) (by
      cases hε : j.1.2.2.2 <;> simp_all [prC, duC])))
    u u' hu hu' huu γ

theorem plus_hφ (hk : 2 ≤ k) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    phiT γ ∈ ⁅isoV2 (quadPlus k K), isoV2 (quadPlus k K)⁆ := by
  obtain ⟨u, u', hu, hu', huu⟩ := plus_hyp (K := K) (k := k) (by omega)
  exact phiT_mem_omega (quadPlus k K) u u' hu hu' huu γ

end PlusLD

end CFSG.Applications.LeanEval.FiveTransitive.DX
