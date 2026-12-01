module

public import LeanEval.Ore.Sporadic.B3B.H5Cube

/-!
# H5a: cube of `φ(x) · sw`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

namespace ConjData

variable {D : ConjData G}

theorem phi_cen (a : F3) : D.φ (Heis.cen a) = D.t ^ a.val := by
  have : (Heis.cen a : Heis frmA) = (Heis.cen 1) ^ a.val := by
    rw [Heis.cen_pow, ZMod.natCast_zmod_val]
  rw [this, map_pow, D.ht]

theorem cube_form {x : Heis frmA} {sw : G} {s : S} (h : D.Acts sw ⟨0, s⟩) :
    (D.φ x * sw) ^ 3 = D.φ (x * iota ⟨0, s⟩ x * iota ⟨0, s⟩ (iota ⟨0, s⟩ x)) * sw ^ 3 := by
  have h1 : sw * D.φ x * sw⁻¹ = D.φ (iota ⟨0, s⟩ x) := h x
  have h2 : sw * D.φ (iota ⟨0, s⟩ x) * sw⁻¹ = D.φ (iota ⟨0, s⟩ (iota ⟨0, s⟩ x)) := h _
  calc (D.φ x * sw) ^ 3
      = D.φ x * (sw * D.φ x * sw⁻¹) * (sw * (sw * D.φ x * sw⁻¹) * sw⁻¹) * sw ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; group
    _ = _ := by rw [h1, h2, map_mul, map_mul]

theorem heis_cube (v : V) (s : S) :
    ((⟨v, 0⟩ : Heis frmA) * iota ⟨0, s⟩ ⟨v, 0⟩ * iota ⟨0, s⟩ (iota ⟨0, s⟩ ⟨v, 0⟩)) =
      ⟨v + act s v + act s (act s v), (kappa ⟨v, s⟩ : F3)⟩ := by
  refine Heis.ext ?_ ?_
  · simp [Heis.mul_def, iota_apply, act_zero]
  · simp only [Heis.mul_def, iota_apply, act_zero, Om_zero_left, add_zero, zero_add, frmA_B, kappa_eq]

end ConjData

namespace CubeData

variable {D : ConjData G} (C : CubeData D)

theorem cube_lift (i : Fin 4) (v : V) (hN : v + act (repsSn i.val) v + act (repsSn i.val) (act (repsSn i.val) v) = 0) :
    (D.φ ⟨v, 0⟩ * C.scw i) ^ 3 = D.t ^ (kappa ⟨v, repsSn i.val⟩).val := by
  rw [ConjData.cube_form (C.scw_acts i), C.scw_cube i, mul_one, ConjData.heis_cube, hN]
  exact D.phi_cen _

end CubeData

end CFSG.LeanEval.Ore.B3B
