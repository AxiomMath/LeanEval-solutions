module

public import LeanEval.FiveTransitive.F4E

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

theorem refl_37 : reflect Tag.F4 (sidx 1) (rp 40) = rp 37 := by decide +kernel
theorem refl_30 : reflect Tag.F4 (sidx 0) (rp 37) = rp 30 := by decide +kernel
theorem refl_27 : reflect Tag.F4 (sidx 2) (rp 30) = rp 27 := by decide +kernel
theorem refl_34 : reflect Tag.F4 (sidx 2) (rp 37) = rp 34 := by decide +kernel
theorem refl_33 : reflect Tag.F4 (sidx 1) (rp 34) = rp 33 := by decide +kernel
theorem refl_25 : reflect Tag.F4 (sidx 1) (rp 28) = rp 25 := by decide +kernel
theorem refl_35 : reflect Tag.F4 (sidx 0) (rp 28) = rp 35 := by decide +kernel
theorem comm_27_25 : commList 27 25 = [(1, 1, 28), (1, 2, 30)] := by decide +kernel

/-- A subgroup of the Levi, normalised by it and containing the long root group `x_{1220}`, is the
whole Levi. -/
theorem L1_le_of_normal (M : Subgroup (adjointGroup Tag.F4 F)) (hnorm : ∀ g ∈ L1 F, ∀ m ∈ M, g * m * g⁻¹ ∈ M)
    (h40 : ∀ c : F, pinF F (rp 40) (Multiplicative.ofAdd c) ∈ M) : L1 F ≤ M := by
  have conjR : ∀ (k : ℕ) (hk : k < 3) (p p' : ℕ), 24 ≤ p → p ≤ 47 →
      reflect Tag.F4 (sidx k) (rp p) = rp p' →
      (∀ c : F, pinF F (rp p) (Multiplicative.ofAdd c) ∈ M) →
      ∀ c : F, pinF F (rp p') (Multiplicative.ofAdd c) ∈ M := by
    intro k hk p p' hp1 hp2 hr hP c
    have := hnorm (nW F (sidx k)) (nW_mem_L1 hk) _ (hP c)
    rwa [nW_conj _ (rp_root_pos hp1 hp2).1, hr] at this
  have P37 := conjR 1 (by norm_num) 40 37 (by norm_num) (by norm_num) refl_37 h40
  have P30 := conjR 0 (by norm_num) 37 30 (by norm_num) (by norm_num) refl_30 P37
  have P27 := conjR 2 (by norm_num) 30 27 (by norm_num) (by norm_num) refl_27 P30
  have P34 := conjR 2 (by norm_num) 37 34 (by norm_num) (by norm_num) refl_34 P37
  have P33 := conjR 1 (by norm_num) 34 33 (by norm_num) (by norm_num) refl_33 P34
  have P28 : ∀ c : F, pinF F (rp 28) (Multiplicative.ofAdd c) ∈ M := by
    intro c
    have h := tabK (F := F) (i := 27) (j := 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) c 1
    rw [comm_27_25] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow, pow_one] at h
    have hy : pinF F (rp 25) (Multiplicative.ofAdd (1 : F)) ∈ L1 F := pinF_mem_L1 (by decide) 1
    have hm : ⁅pinF F (rp 27) (Multiplicative.ofAdd c), pinF F (rp 25) (Multiplicative.ofAdd (1 : F))⁆ ∈ M := by
      rw [commutatorElement_def]
      have h1 := hnorm _ hy _ (M.inv_mem (P27 c))
      have e : pinF F (rp 27) (Multiplicative.ofAdd c) * pinF F (rp 25) (Multiplicative.ofAdd (1 : F)) *
          (pinF F (rp 27) (Multiplicative.ofAdd c))⁻¹ * (pinF F (rp 25) (Multiplicative.ofAdd (1 : F)))⁻¹ =
          pinF F (rp 27) (Multiplicative.ofAdd c) *
          (pinF F (rp 25) (Multiplicative.ofAdd (1 : F)) * (pinF F (rp 27) (Multiplicative.ofAdd c))⁻¹ *
            (pinF F (rp 25) (Multiplicative.ofAdd (1 : F)))⁻¹) := by group
      rw [e]
      exact M.mul_mem (P27 c) h1
    rw [h] at hm
    have := M.mul_mem hm (M.inv_mem (P30 c))
    simpa using this
  have P25 := conjR 1 (by norm_num) 28 25 (by norm_num) (by norm_num) refl_25 P28
  have P35 := conjR 0 (by norm_num) 28 35 (by norm_num) (by norm_num) refl_35 P28
  have Ppos : ∀ p ∈ Lpos, ∀ c : F, pinF F (rp p) (Multiplicative.ofAdd c) ∈ M := by
    intro p hp
    simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [P25, P27, P28, P30, P33, P34, P35, P37, h40]
  have hXs : ∀ k : Fin 3, ∀ c : F, Xs F (sidx k.val) c ∈ M := by
    intro k c
    rw [Xs_eq]
    exact Ppos _ (spos_mem k) c
  have hYs : ∀ k : Fin 3, ∀ c : F, Ys F (sidx k.val) c ∈ M := by
    intro k c
    rw [Ys_eq]
    exact hnorm _ (nW_mem_L1 k.2) _ (hXs k c)
  have hn : ∀ k : Fin 3, nW F (sidx k.val) ∈ M := by
    intro k
    have : nW F (sidx k.val) = nWt F (sidx k.val) 1 := rfl
    rw [this, nWt_eq]
    exact M.mul_mem (M.mul_mem (hXs k _) (hYs k _)) (hXs k _)
  rw [L1, Subgroup.closure_le]
  rintro g (⟨p, hp, c, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact Ppos p hp c
  · exact hn ⟨k, hk⟩

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
