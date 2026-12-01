module

public import LeanEval.Ore.Sporadic.J4C.Cls3T
public import LeanEval.Ore.Sporadic.J4C.Special

/-!
# J4-3A, the two special classes: the `J`-side facts (classes 5, 6 = `kk = 4, 5`)

`hJ_special6 : ∃ γ : Gam, rho γ = tauC 5 ∧ (γ : J) ∈ commutatorSet J` (`γ = (c1 c2 c2)^7 = cE · z0`),
`hJ_special5` for the inverse class.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Quasithin.J4M2

theorem clsChk_of_all {k : Nat} (hk : k < 64) : clsChk (k + 1) = true := by
  have h := cls_all
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.2 hk)

theorem clsChk_special6 : baseChk 5 = true ∧ wordChk 5 wSp6 = true := by
  have h := clsChk_of_all (k := 4) (by norm_num)
  simpa [clsChk] using h

theorem clsChk_special5 : baseChk 4 = true ∧ wordChk 4 wSp5 = true := by
  have h := clsChk_of_all (k := 3) (by norm_num)
  simpa [clsChk] using h

/-- from a word check: `tauC kk = rho (wordGam w)` -/
theorem rho_wordGam_eq {kk : Nat} {w : List Nat} (hb : baseChk kk = true) (hw : wordChk kk w = true) :
    rho (wordGam w) = tauC kk := by
  have hmem : rho (wordGam w) ∈ Gp := ⟨wordGam w, rfl⟩
  refine perm_eq_of_base hmem (tauC_mem hb) (fun j hj => ?_)
  rw [app_rho_wordGam w (by omega), ← clsT_app hb j (by omega)]
  simp only [wordChk, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
  exact hw j hj

/-- the `J`-element of a letter word -/
@[expose] noncomputable def gelt (a : Nat) : J :=
  if a = 0 then c1 else if a = 1 then c1⁻¹ else if a = 2 then c2 else c2⁻¹

theorem gamL_val (a : Nat) : ((gamL a : Gam) : J) = gelt a := by
  unfold gamL gelt
  split_ifs <;> rfl

theorem coe_wordGam : ∀ w : List Nat, ((wordGam w : Gam) : J) = (w.map gelt).prod
  | [] => rfl
  | a :: w => by
    have e : wordGam (a :: w) = gamL a * wordGam w := by simp [wordGam]
    rw [e, List.map_cons, List.prod_cons, ← gamL_val a, ← coe_wordGam w]
    rfl

theorem flat_prod (l : List Nat) (n : Nat) :
    ((((List.range n).flatMap fun _ => l).map gelt).prod : J) = ((l.map gelt).prod) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.prod_append, ih]
    simp [pow_succ]

theorem wSp6_val : ((wordGam wSp6 : Gam) : J) = (c1 * c2 * c2) ^ 7 := by
  rw [coe_wordGam, wSp6, flat_prod]
  simp [gelt, mul_assoc]

theorem word5_val : (([3, 3, 1].map gelt).prod : J) = (c1 * c2 * c2)⁻¹ := by
  simp [gelt, mul_assoc, mul_inv_rev]

theorem wSp5_val : ((wordGam wSp5 : Gam) : J) = ((c1 * c2 * c2) ^ 7)⁻¹ := by
  rw [coe_wordGam, wSp5, flat_prod, word5_val, inv_pow]

theorem pow7_eq : (c1 * c2 * c2) ^ 7 = cE * eta uJ 11 1131 := by
  rw [← wordval_eq_pow]; exact wEq

theorem hJ_special6 : ∃ γ : Gam, rho γ = tauC 5 ∧ (γ : J) ∈ commutatorSet J := by
  obtain ⟨hb, hw⟩ := clsChk_special6
  refine ⟨wordGam wSp6, rho_wordGam_eq hb hw, ?_⟩
  rw [wSp6_val, pow7_eq]
  obtain ⟨x, y, h⟩ := tzSpecial
  exact ⟨x, y, h⟩

theorem hJ_special5 : ∃ γ : Gam, rho γ = tauC 4 ∧ (γ : J) ∈ commutatorSet J := by
  obtain ⟨hb, hw⟩ := clsChk_special5
  refine ⟨wordGam wSp5, rho_wordGam_eq hb hw, ?_⟩
  rw [wSp5_val, pow7_eq]
  obtain ⟨x, y, h⟩ := tzSpecial_inv
  exact ⟨y, x, h⟩

end CFSG.LeanEval.Ore.J4C
