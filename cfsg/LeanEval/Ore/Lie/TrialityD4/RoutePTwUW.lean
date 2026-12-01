module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwLayer
public import CFSG.LieType.Steinberg.Adjoint.CommAll
public import CFSG.LieType.Steinberg.TypeExceptional
public import CFSG.LieType.Steinberg.Adjoint.Unipotent
public import CFSG.LieType.Chevalley.PerfectSimpleRoot
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp

/-!
# Twisted route P: weight filtrations of an adjoint unipotent group

`UW w k = ⨆ X_α` over the roots (any type `τ`) of weight `w α ≥ k` (`w` additive).  A torus-type element `g`
acting on each `X_α` by a scalar `χ α` with `χ α ≠ 1` on weight `k` has no fixed point on
`UW w k / UW w (k+1)` (`uw_layer`, from `Layer.layer_fpf`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.UW

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement

variable {τ : Tag} {K : Type} [Field K]

local notation "𝕏" => rootGroup (rootOperatorFamily τ) K
local notation "𝕩" => xPar (rootOperatorFamily τ)

/-- roots of weight at least `k` -/
@[expose] def Psi (w : (Fin τ.rank → ℤ) →+ ℤ) (k : ℤ) : Set (Fin τ.rank → ℤ) :=
  {α | IsRoot τ α ∧ k ≤ w α}

/-- the weight filtration of the adjoint unipotent group -/
@[expose] def UW (K : Type) [Field K] (w : (Fin τ.rank → ℤ) →+ ℤ) (k : ℤ) :
    Subgroup (adjointGroup τ K) :=
  ⨆ α ∈ Psi w k, rootGroup (rootOperatorFamily τ) K α

variable (w : (Fin τ.rank → ℤ) →+ ℤ)

theorem rootGroup_le_UW {k : ℤ} {β : Fin τ.rank → ℤ} (hβ : k ≤ w β) : 𝕏 β ≤ UW K w k := by
  by_cases h : IsRoot τ β
  · exact fun x hx => Layer.mem_biSup (fun α => 𝕏 α) (Psi w k) ⟨h, hβ⟩ hx
  · rw [rootGroup_of_not_isRoot h]; exact bot_le

theorem comm_mem_UW {k l : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) {α γ : Fin τ.rank → ℤ}
    (hα : α ∈ Psi w k) (hγ : γ ∈ Psi w l) {x y : adjointGroup τ K} (hx : x ∈ 𝕏 α)
    (hy : y ∈ 𝕏 γ) : x * y * x⁻¹ * y⁻¹ ∈ UW K w (k + l) := by
  by_cases hαγ : α = γ
  · subst hαγ
    obtain ⟨c, rfl⟩ := (mem_rootGroup_iff hα.1 x).1 hx
    obtain ⟨d, rfl⟩ := (mem_rootGroup_iff hα.1 y).1 hy
    have : 𝕩 α c * 𝕩 α d * (𝕩 α c)⁻¹ * (𝕩 α d)⁻¹ = 1 := by
      rw [xPar_neg, xPar_neg, ← xPar_add, ← xPar_add, ← xPar_add,
        show c + d + -c + -d = 0 by ring, xPar_zero]
    rw [this]; exact one_mem _
  · have hlin : LinIndepPair α γ := by
      by_contra h
      rcases TagRoots.eq_or_eq_neg_of_not_linIndepPair hα.1 hγ.1 h with h' | h'
      · exact hαγ h'
      · have := congrArg w h'
        rw [map_neg] at this
        have := hα.2; have := hγ.2; omega
    have key := commutator_mem_openCone_of_linIndepPair hα.1 hγ.1 hlin hx hy
    rw [commutatorElement_def] at key
    refine (iSup₂_le fun ε hε => ?_ : (⨆ ε ∈ openCone (adjDatum (rootOperatorFamily τ) K).roots
      α γ, (adjDatum (rootOperatorFamily τ) K).rootGroup ε) ≤ UW K w (k + l)) key
    obtain ⟨-, a, b, ha, hb, rfl⟩ := hε
    refine rootGroup_le_UW w ?_
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    have := hα.2; have := hγ.2
    have h1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith

theorem UW_mono {k l : ℤ} (h : k ≤ l) : UW K w l ≤ UW K w k :=
  iSup₂_le fun α hα x hx => Layer.mem_biSup (fun α => 𝕏 α) (Psi w k) ⟨hα.1, h.trans hα.2⟩ hx

theorem conj_mem_UW {k l : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) {α : Fin τ.rank → ℤ}
    (hα : α ∈ Psi w k) {x : adjointGroup τ K} (hx : x ∈ 𝕏 α) :
    ∀ n ∈ UW K w l, x * n * x⁻¹ ∈ UW K w l := by
  have : UW K w l ≤ (UW K w l).comap (MulAut.conj x).toMonoidHom := iSup₂_le fun γ hγ n hn => by
    change x * n * x⁻¹ ∈ UW K w l
    have e : x * n * x⁻¹ = (x * n * x⁻¹ * n⁻¹) * n := by group
    rw [e]
    refine (UW K w l).mul_mem (UW_mono w (by omega) (comm_mem_UW w hk hl hα hγ hx hn))
      (Layer.mem_biSup (fun α => 𝕏 α) (Psi w l) hγ hn)
  exact fun n hn => this hn

variable {w}

/-- a torus-type element (scalar `χ α` on each root group) -/
@[expose] def IsTorusChar (g : adjointGroup τ K) (χ : (Fin τ.rank → ℤ) → K) : Prop :=
  ∀ α, IsRoot τ α → ∀ c, g * 𝕩 α c * g⁻¹ = 𝕩 α (χ α * c)

theorem IsTorusChar.pow {g : adjointGroup τ K} {χ : (Fin τ.rank → ℤ) → K}
    (hg : IsTorusChar g χ) (n : ℕ) : IsTorusChar (g ^ n) (fun α => χ α ^ n) := by
  induction n with
  | zero => intro α _ c; simp
  | succ n ih =>
    intro α hα c
    rw [pow_succ', mul_inv_rev, show g * g ^ n * 𝕩 α c * ((g ^ n)⁻¹ * g⁻¹) =
      g * (g ^ n * 𝕩 α c * (g ^ n)⁻¹) * g⁻¹ by group, ih α hα, hg α hα]
    congr 1
    simp only [pow_succ]
    ring

theorem IsTorusChar.conj_mem {g : adjointGroup τ K} {χ : (Fin τ.rank → ℤ) → K}
    (hg : IsTorusChar g χ) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) {x : adjointGroup τ K}
    (hx : x ∈ 𝕏 α) : g * x * g⁻¹ ∈ 𝕏 α := by
  obtain ⟨c, rfl⟩ := (mem_rootGroup_iff hα x).1 hx
  rw [hg α hα]; exact xPar_mem hα _

theorem IsTorusChar.commute {g : adjointGroup τ K} {χ : (Fin τ.rank → ℤ) → K}
    (hg : IsTorusChar g χ) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (h1 : χ α = 1)
    {x : adjointGroup τ K} (hx : x ∈ 𝕏 α) : g * x = x * g := by
  obtain ⟨c, rfl⟩ := (mem_rootGroup_iff hα x).1 hx
  have := hg α hα c
  rw [h1, one_mul] at this
  calc g * 𝕩 α c = (g * 𝕩 α c * g⁻¹) * g := by group
    _ = _ := by rw [this]

theorem IsTorusChar.conj_mem_UW {g : adjointGroup τ K} {χ : (Fin τ.rank → ℤ) → K}
    (hg : IsTorusChar g χ) (k : ℤ) : ∀ n ∈ UW K w k, g * n * g⁻¹ ∈ UW K w k := by
  have : UW K w k ≤ (UW K w k).comap (MulAut.conj g).toMonoidHom := iSup₂_le fun γ hγ n hn =>
    Layer.mem_biSup (fun α => 𝕏 α) (Psi w k) hγ (hg.conj_mem hγ.1 hn)
  exact fun n hn => this hn

/-- **No fixed points on a weight layer.** -/
theorem uw_layer [Finite K] (k : ℤ) (hk : 1 ≤ k) {g : adjointGroup τ K}
    {χ : (Fin τ.rank → ℤ) → K} (hg : IsTorusChar g χ)
    (hχ : ∀ α, IsRoot τ α → w α = k → χ α ≠ 1) :
    ∀ y ∈ UW K w k, g * y * g⁻¹ * y⁻¹ ∈ UW K w (k + 1) → y ∈ UW K w (k + 1) := by
  haveI := generated_group_finite τ K
  refine Layer.layer_fpf _ (Psi w k) _ g (UW_mono w (by omega))
    (fun α hα x hx => conj_mem_UW w hk (by omega) hα hx)
    (fun α hα γ hγ x hx y hy => UW_mono w (by omega) (comm_mem_UW w hk hk hα hγ hx hy))
    (fun α hα x hx => hg.conj_mem hα.1 hx) (hg.conj_mem_UW (k + 1)) ?_
  intro α hα x hx
  rcases lt_or_eq_of_le hα.2 with hlt | heq
  · exact Or.inl (rootGroup_le_UW w (by omega) hx)
  · right
    obtain ⟨c, rfl⟩ := (mem_rootGroup_iff hα.1 x).1 hx
    have hne : χ α - 1 ≠ 0 := sub_ne_zero.2 (hχ α hα.1 heq.symm)
    refine ⟨𝕩 α (c / (χ α - 1)), xPar_mem hα.1 _, ?_⟩
    have e : g * 𝕩 α (c / (χ α - 1)) * g⁻¹ * (𝕩 α (c / (χ α - 1)))⁻¹ = 𝕩 α c := by
      rw [hg α hα.1, xPar_neg, ← xPar_add]
      congr 1
      field_simp
      ring
    rw [e, inv_mul_cancel]
    exact one_mem _

end CFSG.LeanEval.Ore.TrialityD4Core.UW
