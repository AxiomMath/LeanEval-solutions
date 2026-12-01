module

public import LeanEval.Ore.Sporadic.J4.P5.X5S
public import LeanEval.Ore.Sporadic.J4.P5.Gen5C
public import LeanEval.Ore.Sporadic.Criteria

/-!
# `J4-P`, `p = 5`: the hypotheses of `Data5` for `J4`, except `|C(t)| = 6720` and `orderOf t = 5`
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2A Subgroup CFSG.LeanEval.Ore

theorem comm_of_words {xw yw gw' : List Int}
    (h : beqW (gw' ++ yw ++ xw) (xw ++ yw) = true) : el gw' ∈ commutatorSet J := by
  have h1 := el_eq_of_beqW h
  rw [el_append, el_append, el_append] at h1
  refine ⟨el xw, el yw, ?_⟩
  rw [commutatorElement_def]
  calc el xw * el yw * (el xw)⁻¹ * (el yw)⁻¹
      = (el gw' * el yw * el xw) * (el xw)⁻¹ * (el yw)⁻¹ := by rw [h1]
    _ = el gw' := by group

theorem wit_mem {i : ℕ} (hi : i < 9) : el (tgtW i) ∈ commutatorSet J := by
  have h := chkWit_true
  unfold chkWit at h
  exact comm_of_words (List.all_eq_true.1 h i (List.mem_range.2 hi))

@[expose] noncomputable def RR : Set J := {r | ∃ i < 7, r = el (gw repsW i)}

theorem hR : ∀ r ∈ RR, tt * r ∈ commutatorSet J := by
  rintro r ⟨i, hi, rfl⟩
  have := wit_mem (by omega : i < 9)
  have e : tgtW i = [1] ++ gw repsW i := by
    unfold tgtW; rw [if_pos hi]
  rwa [e, el_append] at this

theorem rho_lt : ∀ l, l < 64 → rho.getD l 0 < 7 := by
  have h : (List.range 64).all (fun l => decide (rho.getD l 0 < 7)) = true := by decide +kernel
  intro l hl
  exact of_decide_eq_true (List.all_eq_true.1 h l (List.mem_range.2 hl))

theorem hSrep : ∀ s ∈ SS, ∃ u ∈ CC, ∃ r ∈ RR, u * r * u⁻¹ = s := by
  intro s hs
  obtain ⟨l, hl, rfl⟩ := range_of_mem hs
  have h := chkConj_true
  unfold chkConj at h
  have e := el_eq_of_beqW (List.all_eq_true.1 h l (List.mem_range.2 hl))
  rw [el_append, el_append] at e
  refine ⟨el (gw cjW l), el_mem_C _ (ok_gw letters_ok.2.1 l), el (gw repsW (rho.getD l 0)),
    ⟨_, rho_lt l hl, rfl⟩, ?_⟩
  show el (gw cjW l) * el (gw repsW (rho.getD l 0)) * (el (gw cjW l))⁻¹ = el (gw eW l)
  rw [← e]; group

@[expose] noncomputable def x7 : J := el x7W
@[expose] noncomputable def mm : J := el mW
@[expose] noncomputable def cc (i : Fin 9) : J := el (gw csW i)
@[expose, reducible] noncomputable def nn : J := el [9]

theorem nn_conj : nn⁻¹ * tt * nn = tt ^ 2 := by
  have e := el_eq_of_beqW chkN_true
  have h1 : el [-9] = nn⁻¹ := by simp [el, wordProd, nn]
  have h2 : el [1, 1] = tt ^ 2 := by simp [el, wordProd, tt, pow_two]
  rw [show ([-9, 1, 9] : List Int) = [-9] ++ ([1] ++ [9]) from rfl, el_append, el_append] at e
  rw [h2] at e
  rw [← e, h1]
  exact mul_assoc _ _ _

theorem seven_facts : x7 ^ 7 = 1 ∧ x7 ≠ 1 ∧ mm ^ 3 = 1 ∧ mm * x7 * mm⁻¹ = x7 ^ 2 := by
  have h := chk7_true
  unfold chk7 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := el_eq_of_beqW h1
    rwa [el_pw, el_nil] at this
  · exact el_ne_of_beqW h2
  · have := el_eq_of_beqW h3
    rwa [el_pw, el_nil] at this
  · have e := el_eq_of_beqW h4
    rw [el_append, el_append, el_append] at e
    calc mm * x7 * mm⁻¹ = (x7 * x7 * mm) * mm⁻¹ := by rw [show mm * x7 = x7 * x7 * mm from e]
      _ = x7 ^ 2 := by rw [pow_two]; group

theorem x7_mem : x7 ∈ CC := el_mem_C _ letters_ok.2.2.2.2.1
theorem mm_mem : mm ∈ CC := el_mem_C _ letters_ok.2.2.2.2.2.1
theorem cc_mem (i : Fin 9) : cc i ∈ CC := el_mem_C _ (ok_gw letters_ok.2.2.2.2.2.2 i)

theorem w1 : tt * x7 ∈ commutatorSet J := by
  have := wit_mem (by norm_num : 7 < 9)
  have e : tgtW 7 = [1] ++ x7W := by unfold tgtW; simp
  rwa [e, el_append] at this

theorem w2 : tt * x7⁻¹ ∈ commutatorSet J := by
  have := wit_mem (by norm_num : 8 < 9)
  have e : tgtW 8 = [1] ++ invW x7W := by unfold tgtW; simp
  rw [e, el_append, el_inv (ok_ne letters_ok.2.2.2.2.1)] at this
  exact this

theorem dist9 : ∀ i j : Fin 9, i < j → ∀ k : ℕ, k < 7 →
    cc i * x7 * (cc i)⁻¹ ≠ (cc j * x7 * (cc j)⁻¹) ^ k := by
  intro i j hij k hk
  have h := chkDist9_true
  unfold chkDist9 at h
  have := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 i.2)) j (List.mem_range.2 j.2)
  have hlt : decide ((i : ℕ) < j) = true := by simpa using hij
  simp only [hlt, Bool.false_eq_true, false_or] at this
  have h2 := el_ne_of_beqW (List.all_eq_true.1 this k (List.mem_range.2 hk))
  have ey : ∀ i : Fin 9, el (yW i) = cc i * x7 * (cc i)⁻¹ := fun i => by
    unfold yW
    rw [el_append, el_append, el_inv (ok_ne (ok_gw letters_ok.2.2.2.2.2.2 i))]; rfl
  rw [el_pw, ey, ey] at h2
  exact h2

end CFSG.LeanEval.Ore.J4P5
