module

public import LeanEval.FiveTransitive.F4RadRoots
public import LeanEval.FiveTransitive.F4RadConst
public import CFSG.LieType.Chevalley.BruhatCellFactorization
public import CFSG.LieType.Chevalley.ExceptionalLargeEvenCoverTorus

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

variable {F : Type} [Field F]

/-- The root group `x_α(F)` as a homomorphism into the adjoint group of type `F4`. -/
@[expose] noncomputable def pinF4 (F : Type) [Field F] (α : Fin Tag.F4.rank → ℤ) :
    Multiplicative F →* adjointGroup Tag.F4 F :=
  (pinnedHom Tag.F4 F α).codRestrict _ fun c => pinnedX_mem_adjointGroup α c.toAdd

theorem coe_pinF4 (α : Fin Tag.F4.rank → ℤ) (c : Multiplicative F) :
    ((pinF4 F α c : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) = pinnedX Tag.F4 F α c.toAdd := rfl

theorem pinF4_injective (α : Fin Tag.F4.rank → ℤ) : Function.Injective (pinF4 F α) := by
  intro c d h
  exact pinnedHom_injective Tag.F4 F α (congrArg Subtype.val h)

/-- Root groups for non-partner roots commute. -/
theorem pinnedX_comm_of_nil_F4 {α β : Fin Tag.F4.rank → ℤ} (hα : IsRoot .F4 α) (hβ : IsRoot .F4 β)
    (hne : α ≠ β) (hne' : α ≠ -β) (h : commPairs .F4 α β = []) (c d : F) :
    pinnedX Tag.F4 F α c * pinnedX Tag.F4 F β d = pinnedX Tag.F4 F β d * pinnedX Tag.F4 F α c := by
  have hf := (root_commutator_formula.{0} .F4 hα hβ hne hne').2.2.2.2 F c d
  rw [h] at hf
  simp only [List.map_nil, List.prod_nil] at hf
  rw [← pinnedX_neg, ← pinnedX_neg, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hf
  exact hf

theorem pinnedX_comm_self_F4 (α : Fin Tag.F4.rank → ℤ) (c d : F) :
    pinnedX Tag.F4 F α c * pinnedX Tag.F4 F α d = pinnedX Tag.F4 F α d * pinnedX Tag.F4 F α c := by
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

/-- The structure constant of the pair `(β, ρ - β)`. -/
@[expose] noncomputable def f4Eps (F : Type) [Field F] (i : Fin 14) : F :=
  ((commConst Tag.F4 (f4Rad i) (f4Rad (f4Par i)) (1, 1) : ℤ) : F)

theorem pinnedX_comm_partner_F4 (i : Fin 14) (c d : F) :
    pinnedX Tag.F4 F (f4Rad i) c * pinnedX Tag.F4 F (f4Rad (f4Par i)) d *
        pinnedX Tag.F4 F (f4Rad i) (-c) * pinnedX Tag.F4 F (f4Rad (f4Par i)) (-d) =
      pinnedX Tag.F4 F f4Rho (f4Eps F i * c * d) := by
  have hne : f4Rad i ≠ f4Rad (f4Par i) := fun h => f4Par_ne i (f4Rad_injective h).symm
  have hf := (root_commutator_formula.{0} .F4 (isRoot_f4Rad i) (isRoot_f4Rad _) hne
    (f4Rad_ne_neg _ _)).2.2.2.2 F c d
  rw [commPairs_f4_partner] at hf
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul,
    f4Rad_add_par, pow_one] at hf
  rw [hf]
  rfl

theorem f4Eps_ne_zero [Fintype F] (h2 : ringChar F ≠ 2) (i : Fin 14) : f4Eps F i ≠ 0 := by
  have hne : f4Rad i ≠ f4Rad (f4Par i) := fun h => f4Par_ne i (f4Rad_injective h).symm
  have h2' : (2 : F) ≠ 0 := by
    intro h
    have : ringChar F ∣ 2 := by
      have := (CharP.cast_eq_zero_iff F (ringChar F) 2).1 (by exact_mod_cast h)
      exact this
    obtain ⟨n, hp, -⟩ := FiniteField.card F (ringChar F)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  exact F4Aux.commConst_F4_cast_ne_zero h2' (isRoot_f4Rad i) (isRoot_f4Rad _) hne
    (f4Rad_ne_neg _ _) (commPairs_f4_partner i)

end CFSG.Applications.LeanEval.FiveTransitive
