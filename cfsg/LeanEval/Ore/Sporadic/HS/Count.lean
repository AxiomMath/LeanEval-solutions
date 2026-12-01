module

public import LeanEval.Ore.Sporadic.HS.Search

/-!
# HS: class representatives, centraliser bounds and non-conjugacy from search counts
-/

public section

namespace CFSG.LeanEval.Ore.HS

attribute [local instance] commutatorElement

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

/-! ### Powers of tables -/

@[expose] def powC (F : ℕ) : ℕ → ℕ
  | 0 => idC
  | k + 1 => compC F (powC F k)

theorem Act.pow {g : G0} {F : ℕ} (h : Act g F) (k : ℕ) : Act (g ^ k) (powC F k) := by
  induction k with
  | zero => simpa [powC] using Act.one
  | succ k ih => rw [pow_succ']; exact Act.mul h ih

/-! ### Words, commutators -/

/-- Generator codes `0,1,2,3 ↦ a, a⁻¹, b, b⁻¹` (anything above 2 means `b⁻¹`). -/
@[expose] def genG {H : Type*} [Group H] (ga gb : H) : ℕ → H
  | 0 => ga
  | 1 => ga⁻¹
  | 2 => gb
  | _ => gb⁻¹

@[expose] noncomputable def genGrp : ℕ → G0 := genG (a D0) (b D0)

@[expose] noncomputable def gOf (w : List ℕ) : G0 := (w.map genGrp).prod

@[expose] def flipC : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

/-- Inverse word. -/
@[expose] def winv (w : List ℕ) : List ℕ := w.reverse.map flipC

theorem genG_flip {H : Type*} [Group H] (ga gb : H) (z : ℕ) :
    genG ga gb (flipC z) = (genG ga gb z)⁻¹ := by
  match z with
  | 0 => rfl
  | 1 => exact (inv_inv _).symm
  | 2 => rfl
  | 3 => exact (inv_inv _).symm
  | z + 4 => exact (inv_inv _).symm

theorem genGrp_flip (z : ℕ) : genGrp (flipC z) = (genGrp z)⁻¹ := genG_flip _ _ z

theorem genTE_act_gen (ga gb : G0) (hA : Act ga alphaC) (hAi : Act ga⁻¹ alphaiC)
    (hB : Act gb betaC) (hBi : Act gb⁻¹ betaiC) (z : ℕ) :
    Act (genG ga gb z) (genTE z).F ∧ Act (genG ga gb z)⁻¹ (genTE z).I := by
  match z with
  | 0 => exact ⟨hA, hAi⟩
  | 1 => exact ⟨hAi, by rw [show genG ga gb 1 = ga⁻¹ from rfl, inv_inv]; exact hA⟩
  | 2 => exact ⟨hB, hBi⟩
  | z + 3 => exact ⟨hBi, by rw [show genG ga gb (z + 3) = gb⁻¹ from rfl, inv_inv]; exact hB⟩

theorem genTE_act (z : ℕ) : Act (genGrp z) (genTE z).F ∧ Act (genGrp z)⁻¹ (genTE z).I :=
  genTE_act_gen (a D0) (b D0) Act_a Act_ai Act_b Act_bi z

@[expose] def cwWord (p : List ℕ × List ℕ) : List ℕ := p.1 ++ p.2 ++ winv p.1 ++ winv p.2

section generic

variable {H : Type*} [Group H]

theorem prodWinv (gs : ℕ → H) (hflip : ∀ z, gs (flipC z) = (gs z)⁻¹) (w : List ℕ) :
    ((winv w).map gs).prod = (((w.map gs)).prod)⁻¹ := by
  induction w with
  | nil => simp [winv]
  | cons z w ih =>
    simp only [winv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, _root_.mul_inv_rev] at ih ⊢
    rw [ih, hflip]

theorem prodCw (gs : ℕ → H) (hflip : ∀ z, gs (flipC z) = (gs z)⁻¹) (p : List ℕ × List ℕ) :
    ((cwWord p).map gs).prod = ⁅(p.1.map gs).prod, (p.2.map gs).prod⁆ := by
  have h : ∀ u v : List ℕ, ((u ++ v).map gs).prod = (u.map gs).prod * (v.map gs).prod := by
    intro u v; simp
  rw [cwWord, h, h, h, prodWinv gs hflip, prodWinv gs hflip, commutatorElement_def]

end generic

theorem gOf_cw (p : List ℕ × List ℕ) : gOf (cwWord p) = ⁅gOf p.1, gOf p.2⁆ :=
  prodCw genGrp genGrp_flip p

theorem wordTE_act (gs : ℕ → G0) (hgs : ∀ z, Act (gs z) (genTE z).F ∧ Act (gs z)⁻¹ (genTE z).I)
    (w : List ℕ) : Act ((w.map gs).prod) (wordTE w).F ∧ Act ((w.map gs).prod)⁻¹ (wordTE w).I := by
  induction w with
  | nil => exact ⟨Act.one, by rw [List.map_nil, List.prod_nil, inv_one]; exact Act.one⟩
  | cons z w ih =>
    obtain ⟨h1, h2⟩ := hgs z
    rw [List.map_cons, List.prod_cons, _root_.mul_inv_rev]
    exact ⟨h1.mul ih.1, ih.2.mul h2⟩


end CFSG.LeanEval.Ore.HS
