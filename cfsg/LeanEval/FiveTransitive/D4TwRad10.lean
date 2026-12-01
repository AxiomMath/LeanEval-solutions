module

public import LeanEval.FiveTransitive.D4TwRad9

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Assembly

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K)

/-- `V 0 = V 1 = F_q`, `V 2 = V 3 = F_{q³}`. -/
@[expose] def VT (σ : K →+* K) : Fin 4 → Type
  | 0 => F0 σ
  | 1 => F0 σ
  | 2 => K
  | 3 => K

instance instAddCommGroupVT (i : Fin 4) : AddCommGroup (VT σ i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (F0 σ))
  | 1 => inferInstanceAs (AddCommGroup (F0 σ))
  | 2 => inferInstanceAs (AddCommGroup K)
  | 3 => inferInstanceAs (AddCommGroup K)

instance instModuleVT (i : Fin 4) : Module (F0 σ) (VT σ i) :=
  match i with
  | 0 => inferInstanceAs (Module (F0 σ) (F0 σ))
  | 1 => inferInstanceAs (Module (F0 σ) (F0 σ))
  | 2 => inferInstanceAs (Module (F0 σ) K)
  | 3 => inferInstanceAs (Module (F0 σ) K)

instance instFiniteVT (i : Fin 4) : Finite (VT σ i) :=
  match i with
  | 0 => inferInstanceAs (Finite (F0 σ))
  | 1 => inferInstanceAs (Finite (F0 σ))
  | 2 => inferInstanceAs (Finite K)
  | 3 => inferInstanceAs (Finite K)

/-- `(0 1)(2 3)`. -/
@[expose] def par4 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

theorem par4_par4 : ∀ i, par4 (par4 i) = i := by decide

variable (hσ3 : ∀ c, σ (σ (σ c)) = c)
include hσ3

/-- the pairings -/
@[expose] noncomputable def bT (i : Fin 4) : VT σ i →ₗ[F0 σ] VT σ (par4 i) →ₗ[F0 σ] F0 σ :=
  match i with
  | 0 => ((cst 0 : ℤ) : F0 σ) • LinearMap.mul (F0 σ) (F0 σ)
  | 1 => ((cst 1 : ℤ) : F0 σ) • LinearMap.mul (F0 σ) (F0 σ)
  | 2 => bA σ hσ3
  | 3 => bB σ hσ3

/-- the root-group homomorphisms -/
@[expose] noncomputable def xT (i : Fin 4) : Multiplicative (VT σ i) →* G σ :=
  match i with
  | 0 => xFix σ hσ3 0 (by decide)
  | 1 => xFix σ hσ3 1 (by decide)
  | 2 => YHom σ hσ3 (m := 2) (Or.inl rfl)
  | 3 => YHom σ hσ3 (m := 5) (Or.inr rfl)

omit hσ3 in
theorem commute_Y_theta {m : Fin 8} (c d : K) :
    Commute (Y σ m c) (pinnedX TwistTag.D4.tag K theta d) :=
  (((commute_pinnedX_rad_theta m (R := K) _ _).mul_left (commute_pinnedX_rad_theta (rho m) (R := K) _ _))).mul_left
    (commute_pinnedX_rad_theta (rho (rho m)) (R := K) _ _)

omit hσ3 in
theorem commute_G {g h : G σ} (hc : Commute (g : ModGL TwistTag.D4.tag K) (h : ModGL TwistTag.D4.tag K)) :
    Commute g h := Subtype.ext hc.eq

theorem xT_zG_commute (i : Fin 4) (a : Multiplicative (VT σ i)) (c : Multiplicative (F0 σ)) :
    Commute (xT σ hσ3 i a) (zG σ hσ3 c) := by
  apply commute_G
  fin_cases i
  · exact commute_pinnedX_rad_theta 0 (R := K) _ _
  · exact commute_pinnedX_rad_theta 1 (R := K) _ _
  · exact commute_Y_theta σ (m := 2) _ _
  · exact commute_Y_theta σ (m := 5) _ _

end Assembly

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
