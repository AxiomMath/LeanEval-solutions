module

public import LeanEval.FiveTransitive.LieDXOmega
public import LeanEval.FiveTransitive.LieDXW
public import Mathlib.Tactic.LinearCombination

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open CFSG.Applications.LeanEval.FiveTransitive.BX Matrix CFSG.Applications.LeanEval.FiveTransitive.BX CFSG.Applications.LeanEval.FiveTransitive.SL2
open scoped commutatorElement

variable {K : Type} [Field K] {I : Type} [DecidableEq I]

/-- The coordinate swap `(p; w; r) ↔ ((w_a,w_b); w with (a,b,c,d) := (p,r); (w_c,w_d))`. -/
@[expose] noncomputable def sigmaMap (a b c d : I) : V2 K (I → K) →ₗ[K] V2 K (I → K) where
  toFun x := (![x.2.1 a, x.2.1 b],
    fun y => if y = a then x.1 0 else if y = b then x.1 1 else if y = c then x.2.2 0
      else if y = d then x.2.2 1 else x.2.1 y,
    ![x.2.1 c, x.2.1 d])
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> simp
    · funext z; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · funext i; fin_cases i <;> simp
  map_smul' t x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> simp
    · funext z; simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · funext i; fin_cases i <;> simp

theorem sigmaMap_apply (a b c d : I) (x : V2 K (I → K)) :
    sigmaMap a b c d x = (![x.2.1 a, x.2.1 b],
    fun y => if y = a then x.1 0 else if y = b then x.1 1 else if y = c then x.2.2 0
      else if y = d then x.2.2 1 else x.2.1 y,
    ![x.2.1 c, x.2.1 d]) := rfl

variable {a b c d : I}

theorem sigmaMap_sigmaMap (hd : Dist4 a b c d) (x : V2 K (I → K)) :
    sigmaMap a b c d (sigmaMap a b c d x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [sigmaMap_apply, hd.ab.symm]
  · funext y
    by_cases hya : y = a
    · subst hya; simp [sigmaMap_apply]
    by_cases hyb : y = b
    · subst hyb; simp [sigmaMap_apply, hya]
    by_cases hyc : y = c
    · subst hyc; simp [sigmaMap_apply, hya, hyb]
    by_cases hyd : y = d
    · subst hyd; simp [sigmaMap_apply, hya, hyb, hyc]
    simp [sigmaMap_apply, hya, hyb, hyc, hyd]
  · funext i; fin_cases i <;> simp [sigmaMap_apply, hd.ac.symm, hd.bc.symm, hd.ad.symm, hd.bd.symm, hd.cd.symm]

/-- The swap as a linear automorphism. -/
@[expose] noncomputable def sigmaEquiv (hd : Dist4 a b c d) : V2 K (I → K) ≃ₗ[K] V2 K (I → K) :=
  LinearEquiv.ofLinear (sigmaMap a b c d) (sigmaMap a b c d)
    (LinearMap.ext fun x => sigmaMap_sigmaMap hd x) (LinearMap.ext fun x => sigmaMap_sigmaMap hd x)


theorem sigmaEquiv_apply (hd : Dist4 a b c d) (x : V2 K (I → K)) :
    sigmaEquiv hd x = sigmaMap a b c d x := rfl

theorem sigmaEquiv_symm (hd : Dist4 a b c d) : (sigmaEquiv hd : V2 K (I → K) ≃ₗ[K] V2 K (I → K))⁻¹ = sigmaEquiv hd := by
  apply LinearEquiv.ext; intro x
  show (sigmaEquiv hd).symm x = sigmaEquiv hd x
  rw [LinearEquiv.symm_apply_eq, sigmaEquiv_apply, sigmaEquiv_apply, sigmaMap_sigmaMap hd]

theorem sigma_iso (hd : Dist4 a b c d) (QW : QuadraticForm K (I → K)) (S : (I → K) → K)
    (hQ : ∀ w, QW w = w a * w c + w b * w d + S w)
    (hS : ∀ w w' : I → K, (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → w x = w' x) → S w = S w')
    (x : V2 K (I → K)) : Qv QW (sigmaEquiv hd x) = Qv QW x := by
  rw [sigmaEquiv_apply, sigmaMap_apply]
  simp only [Qv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [hQ, hQ]
  have h := hS (fun y => if y = a then x.1 0 else if y = b then x.1 1 else if y = c then x.2.2 0
      else if y = d then x.2.2 1 else x.2.1 y) x.2.1 (fun y h1 h2 h3 h4 => by simp [h1, h2, h3, h4])
  rw [h]
  simp [hd.ab, hd.ac, hd.ad, hd.bc, hd.bd, hd.cd, hd.ab.symm, hd.ac.symm, hd.ad.symm, hd.bc.symm,
    hd.bd.symm, hd.cd.symm]
  ring


theorem sigma_conj_phiT (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    sigmaEquiv hd * phiT γ * (sigmaEquiv hd)⁻¹ =
      (Lequiv 1 (quad4Hom hd γ) : V2 K (I → K) ≃ₗ[K] V2 K (I → K)) := by
  rw [sigmaEquiv_symm]
  apply LinearEquiv.ext; intro x
  have h1 : ∀ y : V2 K (I → K), phiT γ y = ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ y.1, y.2.1, rmat γ *ᵥ y.2.2) :=
    fun y => rfl
  have h2 : ∀ y : V2 K (I → K), (Lequiv 1 (quad4Hom hd γ) : V2 K (I → K) ≃ₗ[K] V2 K (I → K)) y =
      (y.1, quad4Map a b c d γ y.2.1, y.2.2) := by
    intro y
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show ((1 : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ y.1 = y.1
      simp
    · show rmat (1 : Matrix.SpecialLinearGroup (Fin 2) K) *ᵥ y.2.2 = y.2.2
      rw [rmat_one]; simp
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, h2, h1]
  simp only [sigmaEquiv_apply, sigmaMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; fin_cases i <;> simp [hd.ab, hd.ac, hd.ad, hd.bc, hd.bd, hd.cd, hd.ab.symm, hd.ac.symm,
      hd.ad.symm, hd.bc.symm, hd.bd.symm, hd.cd.symm]
  · funext y
    rw [quad4Map_apply]
    by_cases hya : y = a
    · subst hya; simp
    by_cases hyb : y = b
    · subst hyb; simp [hya]
    by_cases hyc : y = c
    · subst hyc; simp [hya, hyb]
    by_cases hyd : y = d
    · subst hyd; simp [hya, hyb, hyc]
    simp [hya, hyb, hyc, hyd]
  · funext i; fin_cases i <;> simp [hd.ab, hd.ac, hd.ad, hd.bc, hd.bd, hd.cd, hd.ab.symm, hd.ac.symm,
      hd.ad.symm, hd.bc.symm, hd.bd.symm, hd.cd.symm]

theorem comm_normal_conj (QW : QuadraticForm K (I → K)) (σ g : V2 K (I → K) ≃ₗ[K] V2 K (I → K))
    (hσ : σ ∈ isoV2 QW) (hg : g ∈ ⁅isoV2 QW, isoV2 QW⁆) : σ * g * σ⁻¹ ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  have : ⁅isoV2 QW, isoV2 QW⁆.map (MulAut.conj σ).toMonoidHom ≤ ⁅isoV2 QW, isoV2 QW⁆ := by
    rw [Subgroup.map_commutator]
    apply Subgroup.commutator_mono <;>
    · rintro _ ⟨y, hy, rfl⟩
      exact mul_mem (mul_mem hσ hy) (inv_mem hσ)
  exact this ⟨g, hg, rfl⟩


theorem lequiv_quad4_mem_omega (hd : Dist4 a b c d) (QW : QuadraticForm K (I → K)) (S : (I → K) → K)
    (hQ : ∀ w, QW w = w a * w c + w b * w d + S w)
    (hS : ∀ w w' : I → K, (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → w x = w' x) → S w = S w')
    (u u' : I → K) (hu : QW u = 0) (hu' : QW u' = 0) (huu : QuadraticMap.polar QW u u' = 1)
    (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    (Lequiv 1 (quad4Hom hd γ) : V2 K (I → K) ≃ₗ[K] V2 K (I → K)) ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  rw [← sigma_conj_phiT hd γ]
  exact comm_normal_conj QW _ _ (fun x => sigma_iso hd QW S hQ hS x) (phiT_mem_omega QW u u' hu hu' huu γ)

end CFSG.Applications.LeanEval.FiveTransitive.DX
