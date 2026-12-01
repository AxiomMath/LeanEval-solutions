module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Gram
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Levi
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Tor

/-!
# Unitary root elements of `SU₆` inside the Levi, and their action on vectors (char 2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem tv6_mulVec (a b : Fin 6) (hab : a ≠ b) (c : k) (v : Fin 6 → k) :
    ((tv6 a b hab c : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) *ᵥ v = v + Pi.single a (c * v b) := by
  rw [coe_tv6, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext x
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, eq_comm]
  by_cases h : a = x <;> simp [h]

theorem gam_nd1 : ∀ a b : Fin 6, gam a b (nd 1) = 0 := by
  unfold gam gamPos su6Node; decide +kernel

theorem weight0_of_gam (a b : Fin 6) (hab : a ≠ b) :
    IsRoot .F4 (proj (gam a b)) ∧ (proj (gam a b)) (nf 0) = 0 :=
  ⟨isRoot_proj (gam_isRoot a b hab), by rw [su6_proj_nf0]; exact gam_nd1 a b⟩

theorem sum5_of_fixed (a b : Fin 6) (hab : a ≠ b)
    (hfix : CFSG.LieType.Steinberg.TwistedE6.rho (gam a b) = gam a b) : a.val + b.val = 5 := by
  rw [rho_gam a b hab] at hfix
  obtain ⟨h1, h2'⟩ := gam_inj _ _ _ _ (fun h => hab (Fin.rev_injective h).symm) hab hfix
  have := congrArg Fin.val h2'; simp [Fin.val_rev] at this; omega

theorem fix_mem_levi (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) (a b : Fin 6) (hab : a ≠ b)
    (hs : a.val + b.val = 5) (c : k) (hc : θ c = c) :
    su6Hom θ ⟨tv6 a b hab c, tv6_fixed_mem h2 a b hab hs c hc⟩ ∈ LeviN k θ (nf 0) hθ := by
  have hγ := gam_isRoot a b hab
  have hfix : CFSG.LieType.Steinberg.TwistedE6.rho (gam a b) = gam a b := by
    rw [rho_gam a b hab]
    have e1 : b.rev = a := Fin.ext (by simp [Fin.val_rev]; omega)
    have e2 : a.rev = b := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e1, e2]
  obtain ⟨hβ, h0⟩ := weight0_of_gam a b hab
  have hx : su6Hom θ ⟨tv6 a b hab c, tv6_fixed_mem h2 a b hab hs c hc⟩ =
      xFixed θ hγ hfix c hc :=
    Subtype.ext (by rw [su6Hom_val, su6phi_tv6 h2]; rfl)
  rw [hx]
  exact G1N_le_leviN hθ (nf 0) (rootGroup_le_G1N (nf 0) hβ h0 (xFixed_mem θ hγ hfix c hc))

theorem pair_mem_levi (h2 : (2 : k) = 0) (hθ : ∀ c, θ (θ c) = c) (a b : Fin 6) (hab : a ≠ b)
    (hs : a.val + b.val ≠ 5) (c : k) :
    su6Hom θ ⟨_, tv6_pair_mem h2 hθ a b hab c⟩ ∈ LeviN k θ (nf 0) hθ := by
  have hγ := gam_isRoot a b hab
  have hne : CFSG.LieType.Steinberg.TwistedE6.rho (gam a b) ≠ gam a b :=
    fun h => hs (sum5_of_fixed a b hab h)
  obtain ⟨hβ, h0⟩ := weight0_of_gam a b hab
  have hx : su6Hom θ ⟨_, tv6_pair_mem h2 hθ a b hab c⟩ = xPair θ hθ hγ hne c := by
    apply Subtype.ext
    rw [su6Hom_val, xPair_val, map_mul, su6phi_tv6 h2, su6phi_tv6 h2, rho_gam a b hab,
      twistSign_char2 h2, one_mul]
  rw [hx]
  exact G1N_le_leviN hθ (nf 0) (rootGroup_le_G1N (nf 0) hβ h0 (xPair_mem θ hθ hγ hne c))

end CFSG.LeanEval.Ore.TwistedE6Core
