module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Tau
public import CFSG.LieType.Steinberg.TwistedE6.Local

/-!
# `σ ∘ φ₆ = φ₆ ∘ τ` (the `SU₆` embedding)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k] (θ : k →+* k)

/-- `J` over `ℤ` -/
@[expose] def Jz : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun a b => if (a : ℕ) + b = 5 then (-1 : ℤ) ^ (a : ℕ) else 0

theorem Jm_eq : Jm k = Jz.map (Int.castRingHom k) := by
  ext a b; simp only [Jm, Jz, Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp

theorem conj_up : ∀ i : Fin 5, Jz * Eint i.succ i.castSucc * -Jz = -Eint i.rev.castSucc i.rev.succ := by
  unfold Jz Eint; decide +kernel

theorem conj_low : ∀ i : Fin 5, Jz * Eint i.castSucc i.succ * -Jz = -Eint i.rev.succ i.rev.castSucc := by
  unfold Jz Eint; decide +kernel

theorem Eint_transpose (a b : Fin 6) : (Eint a b)ᵀ = Eint b a := by
  ext x y; simp only [Eint, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : y = a ∧ x = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

theorem tauM_tv6 (a b : Fin 6) (h : a ≠ b) (c : k) :
    tauM θ (tv6 a b h c) = 1 + (-(θ c)) • (Jz * Eint b a * -Jz).map (Int.castRingHom k) := by
  have e1 : ∀ (t : k) (X : Matrix (Fin 6) (Fin 6) ℤ),
      (1 + t • X.map (Int.castRingHom k)).map θ = 1 + θ t • X.map (Int.castRingHom k) := by
    intro t X; ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy, map_intCast]
  have hJ : Jm k * -Jm k = 1 := Jm_mul_neg
  rw [tauM, tv6_inv, coe_tv6, single_eq_map, e1, map_neg θ, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, ← Matrix.transpose_map, Eint_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hJ, Matrix.mul_smul, Matrix.smul_mul, Jm_eq,
    Matrix.map_mul, Matrix.map_mul]
  have hn : (-Jz).map (Int.castRingHom k) = -(Jz.map (Int.castRingHom k)) := by ext x y; simp
  rw [hn]

theorem map_negM (M : Matrix (Fin 6) (Fin 6) ℤ) :
    (-M).map (Int.castRingHom k) = -(M.map (Int.castRingHom k)) := by ext x y; simp

theorem tau_upper (i : Fin 5) (c : k) :
    tau θ (tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c) =
      tv6 i.rev.castSucc i.rev.succ Fin.castSucc_lt_succ.ne (θ c) := by
  apply Subtype.ext
  rw [tau_val, tauM_tv6, conj_up, coe_tv6, single_eq_map, map_negM, smul_neg, neg_smul, neg_neg]

theorem tau_lower (i : Fin 5) (c : k) :
    tau θ (tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c) =
      tv6 i.rev.succ i.rev.castSucc Fin.castSucc_lt_succ.ne' (θ c) := by
  apply Subtype.ext
  rw [tau_val, tauM_tv6, conj_low, coe_tv6, single_eq_map, map_negM, smul_neg, neg_smul, neg_neg]

theorem su6phi_upper (i : Fin 5) (c : k) :
    su6phi k (tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c) =
      e6Data_valid.xm k (Pi.single (su6Node i) 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_su6phi, phi6_upper, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_upper k _ c

theorem su6phi_lower (i : Fin 5) (c : k) :
    su6phi k (tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c) =
      e6Data_valid.xm k (-Pi.single (su6Node i) 1) c := by
  apply e6Data_valid.endo_injective
  rw [endo_su6phi, phi6_lower, e6Data_valid.endo_xm]
  exact e6Data_valid.blockOp_lower k _ c

theorem rhoPerm_su6Node (i : Fin 5) : rhoPerm (su6Node i) = su6Node i.rev := by
  fin_cases i <;> rfl

theorem sigma_su6phi_simple (i : Fin 5) (c : k) :
    (sigma k θ) (su6phi k (tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c)) =
      su6phi k (tau θ (tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c)) ∧
    (sigma k θ) (su6phi k (tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c)) =
      su6phi k (tau θ (tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c)) := by
  constructor
  · rw [su6phi_upper, tau_upper, su6phi_upper, sigma_xm_single, rhoPerm_su6Node]
  · rw [su6phi_lower, tau_lower, su6phi_lower, sigma_xm_neg_single, rhoPerm_su6Node]

/-- **`σ ∘ φ₆ = φ₆ ∘ τ`.** -/
theorem sigma_su6phi (g : SL(6, k)) : (sigma k θ) (su6phi k g) = su6phi k (tau θ g) := by
  have hall : MonoidHom.eqLocus ((sigma k θ).comp (su6phi k)) ((su6phi k).comp (tau θ)) = ⊤ :=
    eq_top_of_simple _ fun i c => ⟨(sigma_su6phi_simple θ i c).1, (sigma_su6phi_simple θ i c).2⟩
  have hg : g ∈ MonoidHom.eqLocus ((sigma k θ).comp (su6phi k)) ((su6phi k).comp (tau θ)) := by
    rw [hall]; exact Subgroup.mem_top g
  exact hg

/-- the special unitary group `SU₆`: the `τ`-fixed points of `SL₆(k)` -/
@[expose] def SU6 : Subgroup SL(6, k) := MonoidHom.eqLocus (tau θ) (MonoidHom.id _)

/-- **`su6Hom : SU₆ →* fixedGroup k θ`** -/
@[expose] def su6Hom : SU6 θ →* fixedGroup k θ :=
  ((su6phi k).comp (SU6 θ).subtype).codRestrict (fixedGroup k θ) fun g => by
    show (sigma k θ) (su6phi k g) = su6phi k g
    rw [sigma_su6phi]
    have : tau θ (g : SL(6, k)) = g := g.2
    rw [this]

theorem su6Hom_val (g : SU6 θ) : ((su6Hom θ g : fixedGroup k θ) : e6Data_valid.minGroup k) =
    su6phi k (g : SL(6, k)) := rfl

end CFSG.LeanEval.Ore.TwistedE6Core
