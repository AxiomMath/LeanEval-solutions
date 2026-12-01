module

public import LeanEval.FiveTransitive.E6TwRad8

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Assembly

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K)

/-- `V (inl _) = F_q`, `V (inr _) = F_{q²}`. -/
@[expose] def VT (σ : K →+* K) : I → Type
  | .inl _ => F0 σ
  | .inr _ => K

instance instAddCommGroupVT (i : I) : AddCommGroup (VT σ i) :=
  match i with
  | .inl _ => inferInstanceAs (AddCommGroup (F0 σ))
  | .inr _ => inferInstanceAs (AddCommGroup K)

instance instModuleVT (i : I) : Module (F0 σ) (VT σ i) :=
  match i with
  | .inl _ => inferInstanceAs (Module (F0 σ) (F0 σ))
  | .inr _ => inferInstanceAs (Module (F0 σ) K)

instance instFiniteVT (i : I) : Finite (VT σ i) :=
  match i with
  | .inl _ => inferInstanceAs (Finite (F0 σ))
  | .inr _ => inferInstanceAs (Finite K)

theorem commute_G {g h : G σ} (hc : Commute (g : ModGL TwistTag.E6.tag K) (h : ModGL TwistTag.E6.tag K)) :
    Commute g h := Subtype.ext hc.eq

variable (hσ2 : ∀ c, σ (σ c) = c) (hne : σ ≠ RingHom.id K)
include hσ2 hne

/-- the root-group homomorphisms -/
@[expose] noncomputable def xT (i : I) : Multiplicative (VT σ i) →* G σ :=
  match i with
  | .inl j => xFix σ hσ2 hne (rootF j) (rF_rho j)
  | .inr o => YHom σ hσ2 (r := rootO o) (rO_ok o).2.1 (rO_ok o).2.2.1

/-- the pairings -/
@[expose] noncomputable def bT (i : I) : VT σ i →ₗ[F0 σ] VT σ (parI i) →ₗ[F0 σ] F0 σ :=
  match i with
  | .inl j => (mFix σ hσ2 hne (rF_rho j)) • LinearMap.mul (F0 σ) (F0 σ)
  | .inr o => bOrb σ hσ2 hne (rO_ok o)

theorem xT_zG_commute (i : I) (a : Multiplicative (VT σ i)) (c : Multiplicative (F0 σ)) :
    Commute (xT σ hσ2 hne i a) (zG σ hσ2 hne c) := by
  apply commute_G
  match i, a with
  | .inl j, a => exact commute_pinnedX_rad_theta_E6 (rootF j) (R := K) _ _
  | .inr o, a => exact commute_Y_theta_E6 σ (rootO o) _ _

theorem comm_xT_ne (i j : I) (h : j ≠ parI i) (a : VT σ i) (c : VT σ j) :
    ⁅(xT σ hσ2 hne i (Multiplicative.ofAdd a) : G σ),
      (xT σ hσ2 hne j (Multiplicative.ofAdd c) : G σ)⁆ = 1 := by
  refine commutatorElement_eq_one_iff_commute.2 (commute_G σ ?_)
  match i, j, h, a, c with
  | .inl j1, .inl j2, h, a, c =>
    have hne' : rootF j2 ≠ par (rootF j1) := by
      rw [rF_par]; intro e; exact h (by simp [parI, rF_inj e])
    exact X_comm hne' _ _
  | .inl j1, .inr o, _, a, c =>
    exact commute_X_Y_gen σ (cross_FO j1 o).1 (cross_FO j1 o).2 _ _
  | .inr o, .inl j1, _, a, c =>
    exact (commute_X_Y_gen σ (cross_FO j1 o).1 (cross_FO j1 o).2 _ _).symm
  | .inr o, .inr p, h, a, c =>
    have hp : p ≠ parO o := fun e => h (by simp [parI, e])
    obtain ⟨h1, h2, h3, h4⟩ := cross_OO o p hp
    exact commute_Y_Y_gen σ h1 h2 h3 h4 _ _

theorem bT_nd (i : I) (v : VT σ i) (hv : v ≠ 0) : ∃ w, bT σ hσ2 hne i v w ≠ 0 := by
  match i, v, hv with
  | .inl j, v, hv =>
    refine ⟨(1 : F0 σ), ?_⟩
    change mFix σ hσ2 hne (rF_rho j) * ((show F0 σ from v) * 1) ≠ 0
    exact mul_ne_zero (mFix_ne σ hσ2 hne (rF_rho j)) (by rw [mul_one]; exact hv)
  | .inr o, v, hv =>
    exact bOrb_nd σ hσ2 hne (rO_ok o) (c := show K from v) hv

theorem comm_xT (i : I) (a : VT σ i) (c : VT σ (parI i)) :
    ⁅(xT σ hσ2 hne i (Multiplicative.ofAdd a) : G σ),
      (xT σ hσ2 hne (parI i) (Multiplicative.ofAdd c) : G σ)⁆ =
      zG σ hσ2 hne (Multiplicative.ofAdd (bT σ hσ2 hne i a c)) := by
  apply Subtype.ext
  match i, a, c with
  | .inl j, a, c =>
    have key := comm_fix σ hσ2 hne (rF_rho j) (show F0 σ from a) (show F0 σ from c)
    rw [rF_par j] at key
    refine key.trans ?_
    change _ = pinnedX TwistTag.E6.tag K theta (uθ σ hne *
      ((mFix σ hσ2 hne (rF_rho j) * ((show F0 σ from a) * (show F0 σ from c)) : F0 σ) : K))
    rw [mul_assoc]
  | .inr o, a, c =>
    have key := comm_Y_Y σ (a := rootO o) (rO_ok o).2.2.2.1 (rO_ok o).1 (show K from a)
      (show K from c)
    rw [rO_par o] at key
    refine key.trans ?_
    change _ = pinnedX TwistTag.E6.tag K theta (uθ σ hne * (Sg σ (rootO o) a c / uθ σ hne))
    have hn := (uθ_spec σ hσ2 hne).1
    congr 1
    field_simp

end Assembly

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
