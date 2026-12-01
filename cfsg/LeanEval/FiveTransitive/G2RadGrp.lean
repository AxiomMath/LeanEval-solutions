module

public import LeanEval.FiveTransitive.G2RadRoots
public import LeanEval.FiveTransitive.G2RadConst
public import CFSG.LieType.Chevalley.BruhatCellFactorization
public import CFSG.LieType.Chevalley.ExceptionalLargeEvenCoverTorus

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

variable {F : Type} [Field F]

/-- The root group `x_α(F)` as a homomorphism into the adjoint group of type `G2`. -/
@[expose] noncomputable def pinG (F : Type) [Field F] (α : Fin Tag.G2.rank → ℤ) :
    Multiplicative F →* adjointGroup Tag.G2 F :=
  (pinnedHom Tag.G2 F α).codRestrict _ fun c => pinnedX_mem_adjointGroup α c.toAdd

theorem coe_pinG (α : Fin Tag.G2.rank → ℤ) (c : Multiplicative F) :
    ((pinG F α c : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = pinnedX Tag.G2 F α c.toAdd := rfl

theorem pinG_injective (α : Fin Tag.G2.rank → ℤ) : Function.Injective (pinG F α) := by
  intro c d h
  exact pinnedHom_injective Tag.G2 F α (congrArg Subtype.val h)

/-- Root groups for non-partner roots commute. -/
theorem pinnedX_comm_of_nil {α β : Fin Tag.G2.rank → ℤ} (hα : IsRoot .G2 α) (hβ : IsRoot .G2 β)
    (hne : α ≠ β) (hne' : α ≠ -β) (h : commPairs .G2 α β = []) (c d : F) :
    pinnedX Tag.G2 F α c * pinnedX Tag.G2 F β d = pinnedX Tag.G2 F β d * pinnedX Tag.G2 F α c := by
  have hf := (root_commutator_formula.{0} .G2 hα hβ hne hne').2.2.2.2 F c d
  rw [h] at hf
  simp only [List.map_nil, List.prod_nil] at hf
  rw [← pinnedX_neg, ← pinnedX_neg, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hf
  exact hf

theorem pinnedX_comm_self (α : Fin Tag.G2.rank → ℤ) (c d : F) :
    pinnedX Tag.G2 F α c * pinnedX Tag.G2 F α d = pinnedX Tag.G2 F α d * pinnedX Tag.G2 F α c := by
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

/-- The structure constant of the pair `(β, ρ - β)`. -/
@[expose] noncomputable def g2Eps (F : Type) [Field F] (i : Fin 4) : F :=
  ((commConst Tag.G2 (g2Rad i) (g2Rad (g2Par i)) (1, 1) : ℤ) : F)

theorem pinnedX_comm_partner (i : Fin 4) (c d : F) :
    pinnedX Tag.G2 F (g2Rad i) c * pinnedX Tag.G2 F (g2Rad (g2Par i)) d *
        pinnedX Tag.G2 F (g2Rad i) (-c) * pinnedX Tag.G2 F (g2Rad (g2Par i)) (-d) =
      pinnedX Tag.G2 F g2Rho (g2Eps F i * c * d) := by
  have hne : g2Rad i ≠ g2Rad (g2Par i) := fun h => g2Par_ne i (g2Rad_injective h).symm
  have hf := (root_commutator_formula.{0} .G2 (isRoot_g2Rad i) (isRoot_g2Rad _) hne
    (g2Rad_ne_neg _ _)).2.2.2.2 F c d
  rw [commPairs_g2_partner] at hf
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul,
    g2Rad_add_par, pow_one] at hf
  rw [hf]
  rfl

theorem g2Eps_ne_zero' [Fintype F] (h3 : ringChar F ≠ 3) (i : Fin 4) : g2Eps F i ≠ 0 := by
  have hne : g2Rad i ≠ g2Rad (g2Par i) := fun h => g2Par_ne i (g2Rad_injective h).symm
  have hp1 := commPairs_g2_partner i
  have hmem : ((1 : ℕ), (1 : ℕ)) ∈ commPairs .G2 (g2Rad i) (g2Rad (g2Par i)) := by
    rw [hp1]; simp
  obtain ⟨hC, -⟩ := commConst_spec.{0} (isRoot_g2Rad i) (isRoot_g2Rad (g2Par i)) hne
    (g2Rad_ne_neg _ _)
  have hb := hC _ hmem
  have hb2 := abs_commConst_G2_ne_two (isRoot_g2Rad i) (isRoot_g2Rad (g2Par i)) hne
    (g2Rad_ne_neg _ _) hp1
  have hbound : (commConstBound Tag.G2 : ℤ) = 3 := rfl
  rw [hbound] at hb
  intro h
  unfold g2Eps at h
  have hdvd : (ringChar F : ℤ) ∣ commConst Tag.G2 (g2Rad i) (g2Rad (g2Par i)) (1, 1) :=
    (CharP.intCast_eq_zero_iff F (ringChar F) _).1 h
  obtain ⟨n, hp, -⟩ := FiniteField.card F (ringChar F)
  have habs := Int.abs_eq_natAbs (commConst Tag.G2 (g2Rad i) (g2Rad (g2Par i)) (1, 1))
  have hd := Int.natCast_dvd.1 hdvd
  have hle := Nat.le_of_dvd (by omega) hd
  have h2le := hp.two_le
  have hc : ringChar F = 2 ∨ ringChar F = 3 := by omega
  rcases hc with hc | hc
  · rw [hc] at hd; omega
  · exact h3 hc

theorem g2Eps_ne_zero [Fintype F] (_h2 : ringChar F ≠ 2) (h3 : ringChar F ≠ 3) (i : Fin 4) :
    g2Eps F i ≠ 0 := g2Eps_ne_zero' h3 i

end CFSG.Applications.LeanEval.FiveTransitive
