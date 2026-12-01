module

public import CFSG.LieType.Ree.LargeReeEightBlocks

public noncomputable section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover

variable {K : Type} [Field K] (a : ℕ)

/-- The `A₁`-block coordinate for general `a`: `s ↦ x_{α₃}(s) x_{α₀}(s^(2·2^a))`. -/
@[expose] def stdTwoG (s : K) : ModGL F4.tag K :=
  pinnedX F4.tag K (stdTwoRoot 0) s * pinnedX F4.tag K (stdTwoRoot 1) (s ^ (2 * 2 ^ a))

variable {a}

theorem stdTwoG_eq_xUnit (s : K) :
    stdTwoG a s = xUnit F4.tag K largeReeI1 (s ^ (2 * 2 ^ a)) * xUnit F4.tag K largeReeI4 s := by
  have e0 : stdTwoRoot 0 = Pi.single largeReeI4 1 := by decide +kernel
  have e1 : stdTwoRoot 1 = Pi.single largeReeI1 1 := by decide +kernel
  rw [stdTwoG, e0, e1, pinnedX_single, pinnedX_single]
  exact ((largeRee_commute_xx (s ^ (2 * 2 ^ a)) s).eq).symm

variable [Finite K] [CharP K F4.prime]

theorem stdTwoG_mem (hK : Nat.card K = 2 ^ (2 * a + 1)) (s : K) :
    stdTwoG a s ∈ F4.reeFixedOrbitUnipotent K a ⟨0, by decide⟩ := by
  have : Fintype K := Fintype.ofFinite K
  have hs : (s ^ (2 * 2 ^ a)) ^ 2 ^ a = s := by
    rw [← pow_mul, show 2 * 2 ^ a * 2 ^ a = Fintype.card K by
      rw [← Nat.card_eq_fintype_card, hK]; ring, FiniteField.pow_card]
  have h := coe_reeFixedOrbitUnipotent_zero (K := K) (a := a) hK
  have hmem : xUnit F4.tag K largeReeI1 (s ^ (2 * 2 ^ a)) *
      xUnit F4.tag K largeReeI4 ((s ^ (2 * 2 ^ a)) ^ 2 ^ a) ∈
      (F4.reeFixedOrbitUnipotent K a ⟨0, by decide⟩ : Set (ModGL F4.tag K)) := by
    rw [h]
    exact ⟨s ^ (2 * 2 ^ a), rfl⟩
  rw [hs] at hmem
  rw [stdTwoG_eq_xUnit]
  exact hmem

/-- The `B₂`-block coordinate. -/
@[expose] def stdFourG (c d : K) : ModGL F4.tag K :=
  pinnedX F4.tag K (stdFourRoot 0) c * pinnedX F4.tag K (stdFourRoot 1) (c ^ (2 * 2 ^ a)) *
    pinnedX F4.tag K (stdFourRoot 2) d *
    pinnedX F4.tag K (stdFourRoot 3) (d ^ (2 * 2 ^ a) + c ^ 2 * c ^ (2 * 2 ^ a))

theorem stdFourG_eq_largeReeCoord (c d : K) : stdFourG (a := a) c d = largeReeCoord a K c d := by
  have e : ∀ i : Fin 4, stdFourRoot i = largeReeRoot i := by
    intro i
    fin_cases i <;> rfl
  simp only [stdFourG, largeReeCoord, largeReeP, largeReeX, largeReeSigma, e]
  rfl

theorem stdFourG_mem (hK : Nat.card K = 2 ^ (2 * a + 1)) (c d : K) :
    stdFourG (a := a) c d ∈ F4.reeFixedOrbitUnipotent K a ⟨1, by decide⟩ := by
  rw [stdFourG_eq_largeReeCoord]
  exact largeReeCoord_mem hK c d

/-- General-`a` `A₁`-block at position `t`. -/
@[expose] def twoCoordG (t : Fin 4) (s : K) : ModGL F4.tag K :=
  nTwo K t * stdTwoG (a := a) s * (nTwo K t)⁻¹

/-- General-`a` `B₂`-block at position `f`. -/
@[expose] def fourCoordG (f : Fin 4) (c d : K) : ModGL F4.tag K :=
  nFour K f * stdFourG (a := a) c d * (nFour K f)⁻¹

omit [Finite K] in
theorem twoCoordG_eq (t : Fin 4) (s : K) :
    twoCoordG (a := a) t s = pinnedX F4.tag K (twoRoot t 0) s *
      pinnedX F4.tag K (twoRoot t 1) (s ^ (2 * 2 ^ a)) := by
  have e : ∀ n A B : ModGL F4.tag K, n * (A * B) * n⁻¹ = n * A * n⁻¹ * (n * B * n⁻¹) :=
    fun _ _ _ => by group
  rw [twoCoordG, stdTwoG, e, nTwo, conj_relElt_pinnedX _ (isRoot_stdTwoRoot 0),
    conj_relElt_pinnedX _ (isRoot_stdTwoRoot 1)]
  rfl

omit [Finite K] in
theorem fourCoordG_eq (f : Fin 4) (c d : K) :
    fourCoordG (a := a) f c d =
      pinnedX F4.tag K (fourRoot f 0) c * pinnedX F4.tag K (fourRoot f 1) (c ^ (2 * 2 ^ a)) *
        pinnedX F4.tag K (fourRoot f 2) d *
        pinnedX F4.tag K (fourRoot f 3) (d ^ (2 * 2 ^ a) + c ^ 2 * c ^ (2 * 2 ^ a)) := by
  have e : ∀ n A B C D : ModGL F4.tag K, n * (A * B * C * D) * n⁻¹ =
      n * A * n⁻¹ * (n * B * n⁻¹) * (n * C * n⁻¹) * (n * D * n⁻¹) := fun _ _ _ _ _ => by group
  rw [fourCoordG, stdFourG, e, nFour, conj_relElt_pinnedX _ (isRoot_stdFourRoot 0),
    conj_relElt_pinnedX _ (isRoot_stdFourRoot 1), conj_relElt_pinnedX _ (isRoot_stdFourRoot 2),
    conj_relElt_pinnedX _ (isRoot_stdFourRoot 3)]
  rfl

theorem nTwo_memG (t : Fin 4) : nTwo K t ∈ F4.reeGamma K a :=
  (Subgroup.mem_inf.1 (canonicalRep_mem_reeFixedMonomial F4 K a (fixedRelElt_mem _))).2

theorem nFour_memG (f : Fin 4) : nFour K f ∈ F4.reeGamma K a :=
  (Subgroup.mem_inf.1 (canonicalRep_mem_reeFixedMonomial F4 K a (fixedRelElt_mem _))).2

theorem twoCoordG_mem_reeGamma (hK : Nat.card K = 2 ^ (2 * a + 1)) (t : Fin 4) (s : K) :
    twoCoordG (a := a) t s ∈ F4.reeGamma K a :=
  mul_mem (mul_mem (nTwo_memG t) (Subgroup.mem_inf.1 (stdTwoG_mem hK s)).2) (inv_mem (nTwo_memG t))

theorem fourCoordG_mem_reeGamma (hK : Nat.card K = 2 ^ (2 * a + 1)) (f : Fin 4) (c d : K) :
    fourCoordG (a := a) f c d ∈ F4.reeGamma K a :=
  mul_mem (mul_mem (nFour_memG f) (Subgroup.mem_inf.1 (stdFourG_mem hK c d)).2)
    (inv_mem (nFour_memG f))

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
