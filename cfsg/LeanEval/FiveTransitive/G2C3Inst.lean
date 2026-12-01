module

public import LeanEval.FiveTransitive.G2RadFinal
public import LeanEval.FiveTransitive.G2C3Fin
public import CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport.G2Rows

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport
open scoped commutatorElement

namespace G2C3

variable {F : Type} [Field F]

theorem g2Rad_0 : g2Rad 0 = gA := by funext j; fin_cases j <;> rfl
theorem g2Rad_1 : g2Rad 1 = gU := by funext j; fin_cases j <;> rfl
theorem g2Rad_2 : g2Rad 2 = gV := by funext j; fin_cases j <;> rfl
theorem g2Rad_3 : g2Rad 3 = gB := by funext j; fin_cases j <;> rfl
theorem g2Rho_eq : g2Rho = gC := by funext j; fin_cases j <;> rfl

theorem commute_12 [CharP F 3] (a b : F) :
    Commute (pinnedX Tag.G2 F gU a) (pinnedX Tag.G2 F gV b) := by
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  obtain ⟨ε, -, h⟩ := comm_u_v_signed
  have := h (R := F) a b
  have h0 : (((ε * 3 : ℤ) : F)) = 0 := by push_cast; rw [h3, mul_zero]
  rw [h0, zero_mul, pinnedX_zero, commutatorElement_eq_one_iff_commute] at this
  exact this

theorem c01 (a b : F) : Commute (pinnedX Tag.G2 F (g2Rad 0) a) (pinnedX Tag.G2 F (g2Rad 1) b) := by
  rw [g2Rad_0, g2Rad_1]; exact commute_a_u a b
theorem c02 (a b : F) : Commute (pinnedX Tag.G2 F (g2Rad 0) a) (pinnedX Tag.G2 F (g2Rad 2) b) := by
  rw [g2Rad_0, g2Rad_2]; exact commute_a_v a b
theorem c13 (a b : F) : Commute (pinnedX Tag.G2 F (g2Rad 1) a) (pinnedX Tag.G2 F (g2Rad 3) b) := by
  rw [g2Rad_1, g2Rad_3]; exact commute_u_b a b
theorem c23 (a b : F) : Commute (pinnedX Tag.G2 F (g2Rad 2) a) (pinnedX Tag.G2 F (g2Rad 3) b) := by
  rw [g2Rad_2, g2Rad_3]; exact commute_v_b a b
theorem c12 [CharP F 3] (a b : F) :
    Commute (pinnedX Tag.G2 F (g2Rad 1) a) (pinnedX Tag.G2 F (g2Rad 2) b) := by
  rw [g2Rad_1, g2Rad_2]; exact commute_12 a b

/-- Commutation of two radical root groups (other than the pair `(0,3)`). -/
theorem commute_rad [CharP F 3] (i j : Fin 4) (hij : ¬ (i = 0 ∧ j = 3)) (hji : ¬ (i = 3 ∧ j = 0))
    (a b : F) : Commute (pinnedX Tag.G2 F (g2Rad i) a) (pinnedX Tag.G2 F (g2Rad j) b) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact pinnedX_comm_self _ a b
  · exact c01 a b
  · exact c02 a b
  · exact absurd ⟨rfl, rfl⟩ hij
  · exact (c01 b a).symm
  · exact pinnedX_comm_self _ a b
  · exact c12 a b
  · exact c13 a b
  · exact (c02 b a).symm
  · exact (c12 b a).symm
  · exact pinnedX_comm_self _ a b
  · exact c23 a b
  · exact absurd ⟨rfl, rfl⟩ hji
  · exact (c13 b a).symm
  · exact (c23 b a).symm
  · exact pinnedX_comm_self _ a b

theorem comm_03 (a b : F) :
    pinnedX Tag.G2 F (g2Rad 0) a * pinnedX Tag.G2 F (g2Rad 3) b * (pinnedX Tag.G2 F (g2Rad 0) a)⁻¹ *
      (pinnedX Tag.G2 F (g2Rad 3) b)⁻¹ = pinnedX Tag.G2 F g2Rho (a * b) := by
  have h := comm_a_b (K := F) a b
  rw [commutatorElement_def, pinnedX_neg, pinnedX_neg] at h
  rw [g2Rad_0, g2Rad_3, g2Rho_eq, pinnedX_neg, pinnedX_neg]
  exact h

/-- The radical data of `G2` in characteristic `3`. -/
@[expose] noncomputable def g2HD (F : Type) [Field F] [CharP F 3] : HD (adjointGroup Tag.G2 F) F where
  x i := pinG F (g2Rad i)
  z := zG F
  ε := 1
  hε := one_ne_zero
  hz := pinG_injective g2Rho
  hcomm := fun i j a b => by
    refine Subtype.ext ?_
    by_cases h03 : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := h03
      rw [if_pos ⟨rfl, rfl⟩]
      change pinnedX Tag.G2 F (g2Rad 0) a * pinnedX Tag.G2 F (g2Rad 3) b *
        (pinnedX Tag.G2 F (g2Rad 0) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad 3) b)⁻¹ =
        pinnedX Tag.G2 F g2Rho (1 * a * b)
      rw [comm_03, one_mul]
    · rw [if_neg h03]
      by_cases h30 : i = 3 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h30
        rw [if_pos ⟨rfl, rfl⟩]
        change pinnedX Tag.G2 F (g2Rad 3) a * pinnedX Tag.G2 F (g2Rad 0) b *
          (pinnedX Tag.G2 F (g2Rad 3) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad 0) b)⁻¹ =
          pinnedX Tag.G2 F g2Rho (-(1 * a * b))
        have h := comm_03 b a
        rw [← pinnedX_neg, one_mul, mul_comm a b]
        have : (pinnedX Tag.G2 F (g2Rad 0) b * pinnedX Tag.G2 F (g2Rad 3) a *
            (pinnedX Tag.G2 F (g2Rad 0) b)⁻¹ * (pinnedX Tag.G2 F (g2Rad 3) a)⁻¹)⁻¹ =
            pinnedX Tag.G2 F (g2Rad 3) a * pinnedX Tag.G2 F (g2Rad 0) b *
          (pinnedX Tag.G2 F (g2Rad 3) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad 0) b)⁻¹ := by group
        rw [← this, h, pinnedX_neg]
      · rw [if_neg h30]
        have hc := commute_rad i j h03 h30 a b
        change pinnedX Tag.G2 F (g2Rad i) a * pinnedX Tag.G2 F (g2Rad j) b *
          (pinnedX Tag.G2 F (g2Rad i) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad j) b)⁻¹ = 1
        exact mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 hc.eq)
  hzc := fun i a c => commute_pinG_rad_zG i a c

end G2C3

end CFSG.Applications.LeanEval.FiveTransitive
