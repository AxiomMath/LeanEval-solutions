module

public import Mathlib.LinearAlgebra.Trace
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Action
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.TraceWAux
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.TraceWHelp

set_option maxSynthPendingDepth 3

/-!
# `tr(T̃ | W10) = tr(T̃ | V10)` under (B)

Popa–Zagier, Prop. 2: (B) makes `ξ` map `A = ker(1 + S)` and `B = ker(1 + U + U²)` (inside
`V10`) into each other; `A + B = V10`, because `V10` carries a nondegenerate `SL₂(ℤ)`-invariant
pairing and `(A + B)^⊥ = V10^{SL₂(ℤ)} = 0`; and for a map `T` sending `A → B`, `B → A`:
`tr(T, A ∩ B) = tr(T, A + B)`.
-/

@[expose] public section

namespace RamanujanPetersson

theorem V10_le_sup : V10 ≤ A10 ⊔ B10 := by
  rw [V10, Polynomial.degreeLT_eq_span_X_pow, Submodule.span_le]
  intro x hx
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact X_pow_mem_sup k (by omega)

theorem A10_sup_B10 : A10 ⊔ B10 = V10 :=
  le_antisymm (sup_le inf_le_left inf_le_left) V10_le_sup

theorem algAct_A_to_B (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ A10) :
    algAct ξ P ∈ B10 := by
  obtain ⟨η, hη⟩ := hB.2
  refine ⟨algAct_mem_V10 ξ P, ?_⟩
  have h1 : algAct (1 + hk matS) P = 0 := hP.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algAct_mul ξ _ P hP.1,
    algAct_eq_of_pmEq hη P hP.1, algAct_mul _ _ P hP.1, h1, map_zero]

theorem algAct_B_to_A (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ B10) :
    algAct ξ P ∈ A10 := by
  obtain ⟨η, hη⟩ := hB.1
  refine ⟨algAct_mem_V10 ξ P, ?_⟩
  have h1 : algAct (1 + hk matU + hk (matU * matU)) P = 0 := hP.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algAct_mul ξ _ P hP.1,
    algAct_eq_of_pmEq hη P hP.1, algAct_mul _ _ P hP.1, h1, map_zero]

/-- **Node B2a.** Under (B), `ξ` preserves `W10`. -/
theorem algAct_mem_W10 (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ W10) :
    algAct ξ P ∈ W10 := by
  rw [W10_eq] at hP ⊢
  exact ⟨algAct_B_to_A ξ hB P hP.2, algAct_A_to_B ξ hB P hP.1⟩

/-- **Node B2.** Under (B), the traces of `ξ` on `W10` and on `V10` agree. -/
theorem trace_W10_eq_trace_V10 (ξ : HeckeAlg) (hB : PropB ξ) :
    LinearMap.trace ℂ W10 ((algAct ξ).restrict (algAct_mem_W10 ξ hB)) =
      LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) := by
  haveI : FiniteDimensional ℂ V10 :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℂ 11).symm
  set T : V10 →ₗ[ℂ] V10 := (algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P) with hT
  let A' : Submodule ℂ V10 := A10.comap V10.subtype
  let B' : Submodule ℂ V10 := B10.comap V10.subtype
  have hAB : ∀ x ∈ A', T x ∈ B' := fun x hx => algAct_A_to_B ξ hB x hx
  have hBA : ∀ x ∈ B', T x ∈ A' := fun x hx => algAct_B_to_A ξ hB x hx
  have htop : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (V10_le_sup hx)
    have : (⟨x, hx⟩ : V10) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ := Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem_sup (show (⟨a, ha.1⟩ : V10) ∈ A' from ha)
      (show (⟨b, hb.1⟩ : V10) ∈ B' from hb)
  have hC : ∀ x ∈ A' ⊓ B', T x ∈ A' ⊓ B' := fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_inf_eq_trace A' B' T hAB hBA htop hC
  rw [← key]
  have hle : W10 ≤ V10 := fun P hP => hP.1.1
  have hcomap : A' ⊓ B' = W10.comap V10.subtype := by
    ext x
    rw [W10_eq]
    rfl
  let e : (A' ⊓ B' : Submodule ℂ V10) ≃ₗ[ℂ] W10 :=
    (LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)
  rw [← LinearMap.trace_conj' (T.restrict hC) e]
  congr 1

end RamanujanPetersson
