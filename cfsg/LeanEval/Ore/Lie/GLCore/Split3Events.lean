module

public import LeanEval.Ore.Lie.GLCore.Split3Fiber

/-!
# Bad events in `E × E`, `E = Y^⊥` (paper proof §2)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The pair of functionals attached to `f ∈ E × E`. -/
@[expose] def mkL (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (f : Y.dualAnnihilator × Y.dualAnnihilator) : Fin 2 → Module.Dual K V :=
  ![ℓ0 0 + (f.1 : Module.Dual K V), ℓ0 1 + (f.2 : Module.Dual K V)]

@[simp] theorem mkL_zero (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (f : Y.dualAnnihilator × Y.dualAnnihilator) :
    mkL Y ℓ0 f 0 = ℓ0 0 + (f.1 : Module.Dual K V) := rfl

@[simp] theorem mkL_one (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (f : Y.dualAnnihilator × Y.dualAnnihilator) :
    mkL Y ℓ0 f 1 = ℓ0 1 + (f.2 : Module.Dual K V) := rfl

/-- Both rows vanish on `U`. -/
@[expose] def evZero (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    Set (Y.dualAnnihilator × Y.dualAnnihilator) :=
  {f | ∀ i, ∀ u ∈ U, mkL Y ℓ0 f i u = 0}

/-- First row vanishes on `U`. -/
@[expose] def evZero0 (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    Set (Y.dualAnnihilator × Y.dualAnnihilator) :=
  {f | ∀ u ∈ U, mkL Y ℓ0 f 0 u = 0}

/-- Second row is `c` times the first on `U`. -/
@[expose] def evCoef (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V)
    (c : K) : Set (Y.dualAnnihilator × Y.dualAnnihilator) :=
  {f | ∀ u ∈ U, mkL Y ℓ0 f 1 u = c * mkL Y ℓ0 f 0 u}

variable [Finite K] [FiniteDimensional K V]

theorem card_evZero_le (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    Nat.card (evZero Y ℓ0 U) ≤ Nat.card (Y ⊔ U).dualAnnihilator ^ 2 := by
  have h : evZero Y ℓ0 U =
      {e : Y.dualAnnihilator | ∀ u ∈ U, (ℓ0 0 + (e : Module.Dual K V)) u = 0} ×ˢ
      {e : Y.dualAnnihilator | ∀ u ∈ U, (ℓ0 1 + (e : Module.Dual K V)) u = 0} := by
    ext f
    simp only [evZero, Set.mem_setOf_eq, Set.mem_prod, mkL_zero, mkL_one]
    constructor
    · intro hf
      exact ⟨hf 0, hf 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  rw [h, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, pow_two]
  exact Nat.mul_le_mul (card_fiber_le Y U (ℓ0 0) 0) (card_fiber_le Y U (ℓ0 1) 0)


theorem card_evZero0_le (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    Nat.card (evZero0 Y ℓ0 U) ≤
      Nat.card (Y ⊔ U).dualAnnihilator * Nat.card Y.dualAnnihilator := by
  have h : evZero0 Y ℓ0 U =
      {e : Y.dualAnnihilator | ∀ u ∈ U, (ℓ0 0 + (e : Module.Dual K V)) u = 0} ×ˢ
      (Set.univ : Set Y.dualAnnihilator) := by
    ext f
    simp [evZero0]
  rw [h, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, Nat.card_univ]
  exact Nat.mul_le_mul_right _ (card_fiber_le Y U (ℓ0 0) 0)

theorem card_evCoef_le (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V)
    (c : K) :
    Nat.card (evCoef Y ℓ0 U c) ≤
      Nat.card Y.dualAnnihilator * Nat.card (Y ⊔ U).dualAnnihilator := by
  classical
  haveI : Fintype Y.dualAnnihilator := Fintype.ofFinite _
  have e : evCoef Y ℓ0 U c ≃ Σ f1 : Y.dualAnnihilator,
      {e2 : Y.dualAnnihilator // ∀ u ∈ U,
        (ℓ0 1 + (e2 : Module.Dual K V)) u = c * (ℓ0 0 + (f1 : Module.Dual K V)) u} :=
    (Equiv.subtypeEquivRight (fun f => Iff.rfl)).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun (f1 f2 : Y.dualAnnihilator) => ∀ u ∈ U,
        (ℓ0 1 + (f2 : Module.Dual K V)) u = c * (ℓ0 0 + (f1 : Module.Dual K V)) u))
  rw [Nat.card_congr e, Nat.card_sigma]
  calc ∑ f1 : Y.dualAnnihilator, Nat.card {e2 : Y.dualAnnihilator // ∀ u ∈ U,
        (ℓ0 1 + (e2 : Module.Dual K V)) u = c * (ℓ0 0 + (f1 : Module.Dual K V)) u}
      ≤ ∑ _f1 : Y.dualAnnihilator, Nat.card (Y ⊔ U).dualAnnihilator :=
        Finset.sum_le_sum fun f1 _ =>
          card_fiber_le Y U (ℓ0 1) (fun u => c * (ℓ0 0 + (f1 : Module.Dual K V)) u)
    _ = Nat.card Y.dualAnnihilator * Nat.card (Y ⊔ U).dualAnnihilator := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

end CFSG.LeanEval.Ore.GLCore
