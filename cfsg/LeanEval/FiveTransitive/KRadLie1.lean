module

public import LeanEval.FiveTransitive.KRadData
public import LeanEval.FiveTransitive.LeviRadK
public import LeanEval.FiveTransitive.LeviRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

/-- The root group element `x_α(c)` of the adjoint group. -/
@[expose] noncomputable def rpx (τ : Tag) (F : Type) [Field F] (α : Fin τ.rank → ℤ) (c : F) :
    adjointGroup τ F :=
  slPin τ F α (Multiplicative.ofAdd c)

section
variable {τ : Tag} {F : Type} [Field F]

theorem coe_rpx (α : Fin τ.rank → ℤ) (c : F) :
    ((rpx τ F α c : adjointGroup τ F) : ModGL τ F) = pinnedX τ F α c := rfl

theorem rpx_add (α : Fin τ.rank → ℤ) (a b : F) :
    rpx τ F α (a + b) = rpx τ F α a * rpx τ F α b := by
  unfold rpx; rw [ofAdd_add, map_mul]

theorem rpx_zero (α : Fin τ.rank → ℤ) : rpx τ F α 0 = 1 := by
  unfold rpx; rw [ofAdd_zero, map_one]

theorem rpx_neg (α : Fin τ.rank → ℤ) (c : F) : (rpx τ F α c)⁻¹ = rpx τ F α (-c) := by
  unfold rpx; rw [ofAdd_neg, map_inv]

theorem rpx_injective (α : Fin τ.rank → ℤ) : Function.Injective (rpx τ F α) :=
  fun a b h => Multiplicative.ofAdd.injective (slPin_injective α h)

theorem rpx_comm_of_nil {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β)
    (hne : α ≠ β) (hne' : α ≠ -β) (h : commPairs τ α β = []) (c d : F) :
    Commute (rpx τ F α c) (rpx τ F β d) :=
  Subtype.ext (pinnedX_comm_of_nil' hα hβ hne hne' h c d)

theorem rpx_comm_self (α : Fin τ.rank → ℤ) (c d : F) :
    Commute (rpx τ F α c) (rpx τ F α d) :=
  Subtype.ext (pinnedX_comm_self' α c d)

end

namespace KRadData

variable {τ : Tag} (KD : KRadData τ) (F : Type) [Field F]

/-- Generators of `E` inside the adjoint group. -/
@[expose] noncomputable def Egens : Set (adjointGroup τ F) :=
  {g | ∃ α ∈ KD.D.radSet, ∃ c : F, rpx τ F α c = g}

/-- The radical `E` as a subgroup of the adjoint group. -/
@[expose] noncomputable def E0 : Subgroup (adjointGroup τ F) := Subgroup.closure (KD.Egens F)

/-- The central root group `Z`. -/
@[expose] noncomputable def Z0 : Subgroup (adjointGroup τ F) := (slPin τ F KD.D.rho).range

/-- The Levi subgroup. -/
@[expose] noncomputable def L0 : Subgroup (adjointGroup τ F) := Levi τ KD.D'.k F

/-- `K = E · L`. -/
@[expose] noncomputable def K0 : Subgroup (adjointGroup τ F) := KD.E0 F ⊔ KD.L0 F

variable {F} {KD}

theorem rad_k_pos {α : Fin τ.rank → ℤ} (hα : α ∈ KD.D.radSet) : 1 ≤ α KD.D.k := by
  rcases hα with rfl | ⟨i, rfl⟩
  · rw [KD.D.rho_k]; norm_num
  · rw [KD.D.rad_k]

theorem isRoot_of_radSet {α : Fin τ.rank → ℤ} (hα : α ∈ KD.D.radSet) : IsRoot τ α :=
  (KD.D.radSet_pos α hα).1

theorem not_root_add_rho {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) :
    ¬ IsRoot τ (β + KD.D.rho) := by
  intro h
  have h1 := KD.D.bound _ h
  have h2 : (β + KD.D.rho) KD.D.k = 2 := by simp [hk, KD.D.rho_k]
  have h3 := h1.2 h2
  have : β = 0 := by simpa using h3
  exact hβ.ne_zero this

theorem add_mem_radSet {β α : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0)
    (hα : α ∈ KD.D.radSet) (h : IsRoot τ (β + α)) : β + α ∈ KD.D.radSet := by
  rcases hα with rfl | ⟨i, rfl⟩
  · exact (not_root_add_rho hβ hk h).elim
  · obtain ⟨j, hj⟩ := KD.rad_complete _ h (by simp [hk, KD.D.rad_k])
    exact Or.inr ⟨j, hj⟩

theorem hτ' (KD : KRadData τ) : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8 := by
  rcases KD.hτ with h | h <;> simp [h]

theorem rpx_mem_E0 {α : Fin τ.rank → ℤ} (hα : α ∈ KD.D.radSet) (c : F) : rpx τ F α c ∈ KD.E0 F :=
  Subgroup.subset_closure ⟨α, hα, c, rfl⟩

/-- The commutator of a Levi root group with a radical root group. -/
theorem conj_rpx_mem {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) (s : F)
    {α : Fin τ.rank → ℤ} (hα : α ∈ KD.D.radSet) (c : F) :
    rpx τ F β s * rpx τ F α c * (rpx τ F β s)⁻¹ ∈ KD.E0 F := by
  have hαr := isRoot_of_radSet hα
  have hkα := rad_k_pos hα
  have hne : β ≠ α := fun h => by rw [h] at hk; omega
  have hne' : β ≠ -α := fun h => by
    have := congrFun h KD.D.k
    simp at this; omega
  obtain ⟨h1, h2⟩ := simply_laced_root_commutator_unit.{0} τ KD.hτ' hβ hαr hne hne'
  by_cases hr : IsRoot τ (β + α)
  · obtain ⟨-, hform⟩ := h1 hr
    have hG : ⁅rpx τ F β s, rpx τ F α c⁆ =
        rpx τ F (β + α) ((commConst τ β α (1, 1) : F) * s * c) :=
      Subtype.ext (hform F s c)
    have key : rpx τ F β s * rpx τ F α c * (rpx τ F β s)⁻¹ =
        ⁅rpx τ F β s, rpx τ F α c⁆ * rpx τ F α c := by
      rw [commutatorElement_def]; group
    rw [key, hG]
    exact Subgroup.mul_mem _ (rpx_mem_E0 (add_mem_radSet hβ hk hα hr) _) (rpx_mem_E0 hα _)
  · have hc : Commute (rpx τ F β s) (rpx τ F α c) :=
      Subtype.ext (h2 hr F _ (mem_rootSubgroup.2 ⟨s, rfl⟩) _ (mem_rootSubgroup.2 ⟨c, rfl⟩))
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    exact rpx_mem_E0 hα _

theorem conj_rpx_mem_E0 {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hk : β KD.D.k = 0) (s : F)
    {e : adjointGroup τ F} (he : e ∈ KD.E0 F) : rpx τ F β s * e * (rpx τ F β s)⁻¹ ∈ KD.E0 F := by
  refine Subgroup.closure_induction (p := fun e _ => rpx τ F β s * e * (rpx τ F β s)⁻¹ ∈ KD.E0 F)
    ?_ ?_ ?_ ?_ he
  · rintro g ⟨α, hα, c, rfl⟩
    exact conj_rpx_mem hβ hk s hα c
  · simp
  · intro a b _ _ ha hb
    have : rpx τ F β s * (a * b) * (rpx τ F β s)⁻¹ =
        (rpx τ F β s * a * (rpx τ F β s)⁻¹) * (rpx τ F β s * b * (rpx τ F β s)⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ ha hb
  · intro a _ ha
    have : rpx τ F β s * a⁻¹ * (rpx τ F β s)⁻¹ = (rpx τ F β s * a * (rpx τ F β s)⁻¹)⁻¹ := by
      group
    rw [this]; exact Subgroup.inv_mem _ ha

theorem L0_eq_closure : KD.L0 F = Subgroup.closure
    {g | ∃ β, IsRoot τ β ∧ β KD.D'.k = 0 ∧ ∃ c : F, rpx τ F β c = g} := by
  unfold L0 Levi
  congr 1
  ext g
  constructor
  · rintro ⟨β, hβ, hk, c, hc⟩
    exact ⟨β, hβ, hk, c, Subtype.ext hc.symm⟩
  · rintro ⟨β, hβ, hk, c, hc⟩
    exact ⟨β, hβ, hk, c, by rw [← hc]; rfl⟩

theorem L0_normalizes {l : adjointGroup τ F} (hl : l ∈ KD.L0 F) {e : adjointGroup τ F}
    (he : e ∈ KD.E0 F) : l * e * l⁻¹ ∈ KD.E0 F := by
  rw [L0_eq_closure] at hl
  refine Subgroup.closure_induction
    (p := fun l _ => (∀ e ∈ KD.E0 F, l * e * l⁻¹ ∈ KD.E0 F) ∧ ∀ e ∈ KD.E0 F, l⁻¹ * e * l ∈ KD.E0 F)
    ?_ ?_ ?_ ?_ hl |>.1 e he
  · rintro g ⟨β, hβ, hk, c, rfl⟩
    have hk' : β KD.D.k = 0 := by rw [← KD.hk]; exact hk
    refine ⟨fun e he => conj_rpx_mem_E0 hβ hk' c he, fun e he => ?_⟩
    have := conj_rpx_mem_E0 (KD := KD) hβ hk' (-c) he
    rwa [← rpx_neg, inv_inv] at this
  · simp
  · rintro a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have : a * b * e * (a * b)⁻¹ = a * (b * e * b⁻¹) * a⁻¹ := by group
      rw [this]; exact ha1 _ (hb1 e he)
    · have : (a * b)⁻¹ * e * (a * b) = b⁻¹ * (a⁻¹ * e * a) * b := by group
      rw [this]; exact hb2 _ (ha2 e he)
  · rintro a _ ⟨ha1, ha2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [inv_inv]; exact ha2 e he
    · rw [inv_inv] ; exact ha1 e he

theorem K0_le_normalizer : KD.K0 F ≤ Subgroup.normalizer (KD.E0 F) := by
  refine sup_le (Subgroup.le_normalizer) (fun l hl => ?_)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => L0_normalizes hl hh, fun hh => ?_⟩
  have := L0_normalizes (Subgroup.inv_mem _ hl) hh
  have e : l⁻¹ * (l * h * l⁻¹) * (l⁻¹)⁻¹ = h := by group
  rwa [e] at this

theorem E0_le_K0 : KD.E0 F ≤ KD.K0 F := le_sup_left
theorem L0_le_K0 : KD.L0 F ≤ KD.K0 F := le_sup_right

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
