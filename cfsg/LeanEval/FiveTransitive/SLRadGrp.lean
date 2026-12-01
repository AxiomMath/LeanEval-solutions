module

public import LeanEval.FiveTransitive.SLRadRoots
public import CFSG.LieType.Chevalley.BruhatCellFactorization
public import CFSG.LieType.Chevalley.ExceptionalLargeEvenCoverTorus

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The root group `x_α(F)` as a homomorphism into the adjoint group of type `τ`. -/
@[expose] noncomputable def slPin (τ : Tag) (F : Type) [Field F] (α : Fin τ.rank → ℤ) :
    Multiplicative F →* adjointGroup τ F :=
  (pinnedHom τ F α).codRestrict _ fun c => pinnedX_mem_adjointGroup α c.toAdd

section
variable {τ : Tag} {F : Type} [Field F]

theorem coe_slPin (α : Fin τ.rank → ℤ) (c : Multiplicative F) :
    ((slPin τ F α c : adjointGroup τ F) : ModGL τ F) = pinnedX τ F α c.toAdd := rfl

theorem slPin_injective (α : Fin τ.rank → ℤ) : Function.Injective (slPin τ F α) := by
  intro c d h
  exact pinnedHom_injective τ F α (congrArg Subtype.val h)

/-- Root groups for non-partner roots commute. -/
theorem pinnedX_comm_of_nil' {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β)
    (hne : α ≠ β) (hne' : α ≠ -β) (h : commPairs τ α β = []) (c d : F) :
    pinnedX τ F α c * pinnedX τ F β d = pinnedX τ F β d * pinnedX τ F α c := by
  have hf := (root_commutator_formula.{0} τ hα hβ hne hne').2.2.2.2 F c d
  rw [h] at hf
  simp only [List.map_nil, List.prod_nil] at hf
  rw [← pinnedX_neg, ← pinnedX_neg, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hf
  exact hf

theorem pinnedX_comm_self' (α : Fin τ.rank → ℤ) (c d : F) :
    pinnedX τ F α c * pinnedX τ F α d = pinnedX τ F α d * pinnedX τ F α c := by
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

end

namespace SLRadData

variable {τ : Tag} (D : SLRadData τ) (F : Type) [Field F]

/-- The structure constant of the pair `(β, ρ - β)`. -/
@[expose] noncomputable def eps (i : Fin D.n) : F :=
  ((commConst τ (D.rad i) (D.rad (D.par i)) (1, 1) : ℤ) : F)

variable {F}

theorem pinnedX_comm_partner (i : Fin D.n) (c d : F) :
    pinnedX τ F (D.rad i) c * pinnedX τ F (D.rad (D.par i)) d *
        pinnedX τ F (D.rad i) (-c) * pinnedX τ F (D.rad (D.par i)) (-d) =
      pinnedX τ F D.rho (D.eps F i * c * d) := by
  have hne : D.rad i ≠ D.rad (D.par i) := fun h => D.par_ne i (D.rad_injective h).symm
  have hf := (root_commutator_formula.{0} τ (D.isRoot_rad i) (D.isRoot_rad _) hne
    (D.rad_ne_neg _ _)).2.2.2.2 F c d
  rw [D.commPairs_partner] at hf
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul,
    D.rad_add_par, pow_one] at hf
  rw [hf]
  rfl

theorem eps_ne_zero [Fintype F] (i : Fin D.n) : D.eps F i ≠ 0 := by
  have hne : D.rad i ≠ D.rad (D.par i) := fun h => D.par_ne i (D.rad_injective h).symm
  have hmem : ((1 : ℕ), (1 : ℕ)) ∈ commPairs τ (D.rad i) (D.rad (D.par i)) := by
    rw [D.commPairs_partner]; simp
  obtain ⟨hC, -⟩ := commConst_spec.{0} (D.isRoot_rad i) (D.isRoot_rad (D.par i)) hne
    (D.rad_ne_neg _ _)
  have hb := hC _ hmem
  rw [D.constBound] at hb
  intro h
  unfold eps at h
  have hdvd : (ringChar F : ℤ) ∣ commConst τ (D.rad i) (D.rad (D.par i)) (1, 1) :=
    (CharP.intCast_eq_zero_iff F (ringChar F) _).1 h
  obtain ⟨n, hp, -⟩ := FiniteField.card F (ringChar F)
  have habs := Int.abs_eq_natAbs (commConst τ (D.rad i) (D.rad (D.par i)) (1, 1))
  have hle := Nat.le_of_dvd (by omega) (Int.natCast_dvd.1 hdvd)
  have h2le := hp.two_le
  push_cast at hb
  omega

end SLRadData

end CFSG.Applications.LeanEval.FiveTransitive
