module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviDec

/-!
# `ψ(SL₃) ≤ LeviP`, `ψ(LowerUT) ≤ NegL`, `ψ(UpperUT) ≤ PosL` (route P, ²E₆ Levi)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

section
variable (k θ)
/-- weight-0 negative simple root `-α₂`, `-α₃`, `-(α₂+α₃)` of the A₂ factor (relative nodes 2, 3) -/
@[expose] def b2 : Fin (Tag.rank .F4) → ℤ := Pi.single (nf 2) 1
@[expose] def b3 : Fin (Tag.rank .F4) → ℤ := Pi.single (nf 3) 1
end

theorem isRoot_b2 : IsRoot .F4 (Pi.single (nf 2) 1) := .basis _
theorem isRoot_b3 : IsRoot .F4 (Pi.single (nf 3) 1) := .basis _
theorem isRoot_b23 : IsRoot .F4 (Pi.single (nf 2) 1 + Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) := by
  rw [← mem_f4L_iff]; decide +kernel
theorem isRoot_nb23 :
    IsRoot .F4 (-Pi.single (nf 2) 1 + -Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) := by
  rw [← mem_f4L_iff]; decide +kernel
theorem isRoot_b32 : IsRoot .F4 (Pi.single (nf 3) 1 + Pi.single (nf 2) 1 : Fin (Tag.rank .F4) → ℤ) := by
  rw [← mem_f4L_iff]; decide +kernel
theorem isRoot_nb2 : IsRoot .F4 (-Pi.single (nf 2) 1 : Fin (Tag.rank .F4) → ℤ) := isRoot_neg_single _ _
theorem isRoot_nb3 : IsRoot .F4 (-Pi.single (nf 3) 1 : Fin (Tag.rank .F4) → ℤ) := isRoot_neg_single _ _

theorem le_PosL {β} (hβ : IsRoot .F4 β) (h0 : wt1 β = 0) (hp : 0 < ht β) :
    twistedRootGroup k θ β ≤ PosL k θ :=
  le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ 0 < ht β}) =>
    twistedRootGroup k θ β) β ⟨(mem_roots_iff k θ).2 hβ, h0, hp⟩ le_rfl

theorem le_NegL {β} (hβ : IsRoot .F4 β) (h0 : wt1 β = 0) (hn : ht β < 0) :
    twistedRootGroup k θ β ≤ NegL k θ :=
  le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ ht β < 0}) =>
    twistedRootGroup k θ β) β ⟨(mem_roots_iff k θ).2 hβ, h0, hn⟩ le_rfl

theorem pair_mem {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hne : TwistedE6.rho γ ≠ γ)
    {β : Fin (Tag.rank .F4) → ℤ} (hp : proj γ = β) {g : fixedGroup k θ} (c : k)
    (h : (g : e6Data_valid.minGroup k) =
      e6Data_valid.xm k γ c * e6Data_valid.xm k (TwistedE6.rho γ) ((twistSign γ : k) * θ c)) :
    g ∈ twistedRootGroup k θ β :=
  (mem_twistedRootGroup_iff_of_pair θ hγ hp hne g).2 ⟨c, h⟩

theorem pair_form {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hne : TwistedE6.rho γ ≠ γ)
    {β : Fin (Tag.rank .F4) → ℤ} (hp : proj γ = β) {g : fixedGroup k θ}
    (h : g ∈ twistedRootGroup k θ β) :
    ∃ c : k, (g : e6Data_valid.minGroup k) =
      e6Data_valid.xm k γ c * e6Data_valid.xm k (TwistedE6.rho γ) ((twistSign γ : k) * θ c) :=
  (mem_twistedRootGroup_iff_of_pair θ hγ hp hne g).1 h

/-! ### the four simple generators and the corner -/

theorem hne_rho_single (a : Fin (Tag.rank .E6)) (h : rhoPerm a ≠ a) :
    TwistedE6.rho (Pi.single a 1) ≠ Pi.single a 1 := by
  rw [TwistedE6.rho_single]
  intro e
  apply h
  by_contra hh
  have := congrFun e (rhoPerm a)
  simp [Pi.single_apply, hh] at this

theorem hne_rho_neg_single (a : Fin (Tag.rank .E6)) (h : rhoPerm a ≠ a) :
    TwistedE6.rho (-Pi.single a 1) ≠ -Pi.single a 1 := by
  rw [TwistedE6.rho_neg_single]
  intro e
  apply h
  by_contra hh
  have := congrFun e (rhoPerm a)
  simp [Pi.single_apply, hh] at this

theorem proj_nd0 : proj (Pi.single (nd 0) 1) = Pi.single (nf 3) 1 := by
  rw [proj_single]; rfl
theorem proj_nd2 : proj (Pi.single (nd 2) 1) = Pi.single (nf 2) 1 := by
  rw [proj_single]; rfl

theorem psi_t01_mem (c : k) : psiLevi θ hθ (tv 0 1 (by decide) c) ∈
    twistedRootGroup k θ (Pi.single (nf 3) 1) := by
  refine pair_mem (.basis _) (hne_rho_single _ (by rw [rhoPerm_nd0]; decide)) proj_nd0 c ?_
  rw [psi_t01, TwistedE6.rho_single, rhoPerm_nd0, twistSign_single, Int.cast_one, one_mul]

theorem psi_t10_mem (c : k) : psiLevi θ hθ (tv 1 0 (by decide) c) ∈
    twistedRootGroup k θ (-Pi.single (nf 3) 1) := by
  refine pair_mem (isRoot_neg_single _ _) (hne_rho_neg_single _ (by rw [rhoPerm_nd0]; decide))
    (by rw [map_neg, proj_nd0]) c ?_
  rw [psi_t10, TwistedE6.rho_neg_single, rhoPerm_nd0, twistSign_neg_single, Int.cast_one, one_mul]

theorem psi_t12_mem (c : k) : psiLevi θ hθ (tv 1 2 (by decide) c) ∈
    twistedRootGroup k θ (Pi.single (nf 2) 1) := by
  refine pair_mem (.basis _) (hne_rho_single _ (by rw [rhoPerm_nd2]; decide)) proj_nd2 c ?_
  rw [psi_t12, TwistedE6.rho_single, rhoPerm_nd2, twistSign_single, Int.cast_one, one_mul]

theorem psi_t21_mem (c : k) : psiLevi θ hθ (tv 2 1 (by decide) c) ∈
    twistedRootGroup k θ (-Pi.single (nf 2) 1) := by
  refine pair_mem (isRoot_neg_single _ _) (hne_rho_neg_single _ (by rw [rhoPerm_nd2]; decide))
    (by rw [map_neg, proj_nd2]) c ?_
  rw [psi_t21, TwistedE6.rho_neg_single, rhoPerm_nd2, twistSign_neg_single, Int.cast_one, one_mul]

theorem rho_negAC_ne : TwistedE6.rho (-Pi.single nC 1 + -Pi.single nA 1 : Fin (Tag.rank .E6) → ℤ) ≠
    -Pi.single nC 1 + -Pi.single nA 1 := by decide +kernel
theorem rho_posAC_ne : TwistedE6.rho (Pi.single nA 1 + Pi.single nC 1 : Fin (Tag.rank .E6) → ℤ) ≠
    Pi.single nA 1 + Pi.single nC 1 := by decide +kernel
theorem proj_negAC : proj (-Pi.single nC 1 + -Pi.single nA 1 : Fin (Tag.rank .E6) → ℤ) =
    -Pi.single (nf 2) 1 + -Pi.single (nf 3) 1 := by
  rw [map_add, map_neg, map_neg]; congr 2 <;> first | exact proj_nd2 | exact proj_nd0
theorem proj_posAC : proj (Pi.single nA 1 + Pi.single nC 1 : Fin (Tag.rank .E6) → ℤ) =
    Pi.single (nf 3) 1 + Pi.single (nf 2) 1 := by
  rw [map_add]; congr 1 <;> first | exact proj_nd2 | exact proj_nd0

theorem psi_t20_mem (c : k) : psiLevi θ hθ (tv 2 0 (by decide) c) ∈
    twistedRootGroup k θ (-Pi.single (nf 2) 1 + -Pi.single (nf 3) 1) :=
  pair_mem isRoot_negAC rho_negAC_ne proj_negAC _ (psi_t20_val hθ c)

theorem psi_t02_mem (c : k) : psiLevi θ hθ (tv 0 2 (by decide) c) ∈
    twistedRootGroup k θ (Pi.single (nf 3) 1 + Pi.single (nf 2) 1) :=
  pair_mem isRoot_posAC rho_posAC_ne proj_posAC _ (psi_t02_val hθ c)

end CFSG.LeanEval.Ore.TwistedE6Core
