module

public import LeanEval.Ore.Lie.G2.Three.Bridge1
public import LeanEval.Ore.Lie.G2.Three.ModelDefs
public import LeanEval.Ore.Lie.G2.Three.ModelChkV
public import LeanEval.Ore.Lie.G2.Three.ModelChk0
public import LeanEval.Ore.Lie.G2.Three.ModelChk1
public import LeanEval.Ore.Lie.G2.Three.ModelChk2
public import LeanEval.Ore.Lie.G2.Three.ModelChk3
public import LeanEval.Ore.Sporadic.Cert
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# G2(3): the permutation action of `R3 ≤ GL₁₄(F₃)` on 702 vectors

`R3` acts (on the left, through `v ↦ v · g⁻¹`) on the 702 vectors `vv i` of an orbit inside the
7-dimensional invariant subspace of the 14-dimensional adjoint module.  This gives
`ρ : R3 →* Perm (Fin 702)`.
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open CFSG.RankThree.PartTwo.Census.Carrier.G2Three CFSG.LeanEval.Ore.Sporadic

local notation "GL14" => GL (Fin 14) (ZMod 3)
local notation "M14" => Matrix (Fin 14) (Fin 14) (ZMod 3)

/-- Row vectors of length 14 over `F₃`, with the left action of `GL₁₄` by `v ↦ v · g⁻¹`. -/
@[expose] def RowVec : Type := Fin 14 → ZMod 3

instance : DecidableEq RowVec := inferInstanceAs (DecidableEq (Fin 14 → ZMod 3))

instance : MulAction GL14 RowVec where
  smul g v := Matrix.vecMul (show Fin 14 → ZMod 3 from v) ((g⁻¹ : GL14) : M14)
  one_smul v := by
    show Matrix.vecMul (show Fin 14 → ZMod 3 from v) (((1 : GL14)⁻¹ : GL14) : M14) = v
    rw [inv_one, Units.val_one]
    exact Matrix.vecMul_one _
  mul_smul g h v := by
    show Matrix.vecMul (show Fin 14 → ZMod 3 from v) (((g * h)⁻¹ : GL14) : M14) =
      Matrix.vecMul (Matrix.vecMul (show Fin 14 → ZMod 3 from v) ((h⁻¹ : GL14) : M14))
        ((g⁻¹ : GL14) : M14)
    rw [Matrix.vecMul_vecMul, mul_inv_rev, Units.val_mul]

theorem smul_def (g : GL14) (v : RowVec) :
    g • v = Matrix.vecMul (show Fin 14 → ZMod 3 from v) ((g⁻¹ : GL14) : M14) := rfl

@[expose] def vv (i : Fin 702) : RowVec := vecOf (VL.getD i [])

@[expose] def Sset : Set RowVec := Set.range vv


theorem stab_check' : ∀ k < 4, ∀ i < 702, imgf k i < 702 ∧
    vecOf (VL.getD (imgf k i) []) =
      Matrix.vecMul (vecOf (VL.getD i [])) (dec14 (M2L.getD k [])) := by
  intro k hk
  interval_cases k
  exacts [stabk_0, stabk_1, stabk_2, stabk_3]

theorem stab_check : ∀ k < 4, ∀ i < 702, imgf k i < 702 ∧
    vecOf (VL.getD (imgf k i) []) =
      Matrix.vecMul (vecOf (VL.getD i [])) (dec14 (sq14 (gensL.getD k []))) := by
  intro k hk i hi
  rw [sq_check k hk]
  exact stab_check' k hk i hi

theorem VL_nodup : VL.Nodup := List.Nodup.of_map _ VL_codes_nodup

/-! ### Injectivity of `vv` -/

theorem vecOf_inj {l l' : List ℕ} (h1 : l.length = 14) (h2 : l'.length = 14)
    (h3 : ∀ x ∈ l, x < 3) (h4 : ∀ x ∈ l', x < 3) (h : vecOf l = vecOf l') : l = l' := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro k hk hk'
  have hk14 : k < 14 := by omega
  have := congrFun h ⟨k, hk14⟩
  simp only [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hk', Option.getD_some] at this
  have a1 := h3 _ (List.getElem_mem hk)
  have a2 := h4 _ (List.getElem_mem hk')
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at this
  exact this

theorem VL_getD (i : Fin 702) : VL.getD i [] = VL[(i : ℕ)]'(by rw [VL_len]; exact i.2) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [VL_len]; exact i.2)]; rfl

theorem VL_mem_ok (i : Fin 702) : (VL.getD i []).length = 14 ∧ ∀ x ∈ VL.getD i [], x < 3 := by
  have h := VL_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmem : VL.getD i [] ∈ VL := by rw [VL_getD]; exact List.getElem_mem _
  exact h _ hmem

theorem vv_injective : Function.Injective vv := by
  intro i j h
  have := vecOf_inj (VL_mem_ok i).1 (VL_mem_ok j).1 (VL_mem_ok i).2 (VL_mem_ok j).2 h
  rw [VL_getD, VL_getD] at this
  exact Fin.ext ((List.Nodup.getElem_inj_iff VL_nodup).1 this)

/-! ### Stability of the vector set under `R3` -/

theorem inv_coe_of {g : GL14} {c : List ℕ} (hg : (g : M14) = dec14 c) (h3 : g ^ 3 = 1) :
    ((g⁻¹ : GL14) : M14) = dec14 (sq14 c) := by
  rw [inv_eq_sq h3, coe_sq hg]

theorem smul_vv_gen (k : ℕ) (hk : k < 4) {g : GL14} (hg : (g : M14) = dec14 (gensL.getD k []))
    (h3 : g ^ 3 = 1) (i : Fin 702) :
    ∃ j : Fin 702, g • vv i = vv j ∧ (j : ℕ) = imgf k i := by
  have h := stab_check k hk i i.2
  refine ⟨⟨imgf k i, h.1⟩, ?_, rfl⟩
  rw [smul_def, inv_coe_of hg h3]
  exact h.2.symm

theorem stable_gen_x0 : ∀ s ∈ Sset, gX 0 • s ∈ Sset := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, -⟩ := smul_vv_gen 0 (by omega) (g := gX 0) coe_gX0 gens_pow_three.1 i
  exact ⟨j, hj.symm⟩

theorem stable_gen_x1 : ∀ s ∈ Sset, gX 1 • s ∈ Sset := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, -⟩ := smul_vv_gen 1 (by omega) (g := gX 1) coe_gX1 gens_pow_three.2.1 i
  exact ⟨j, hj.symm⟩

theorem stable_gen_y0 : ∀ s ∈ Sset, gY 0 • s ∈ Sset := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, -⟩ := smul_vv_gen 2 (by omega) (g := gY 0) coe_gY0 gens_pow_three.2.2.1 i
  exact ⟨j, hj.symm⟩

theorem stable_gen_y1 : ∀ s ∈ Sset, gY 1 • s ∈ Sset := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, -⟩ := smul_vv_gen 3 (by omega) (g := gY 1) coe_gY1 gens_pow_three.2.2.2 i
  exact ⟨j, hj.symm⟩

theorem stable_gens {g : GL14} (hg : g = gX 0 ∨ g = gX 1 ∨ g = gY 0 ∨ g = gY 1) :
    ∀ s ∈ Sset, g • s ∈ Sset := by
  rcases hg with rfl | rfl | rfl | rfl
  exacts [stable_gen_x0, stable_gen_x1, stable_gen_y0, stable_gen_y1]

theorem pow_three_gens {g : GL14} (hg : g = gX 0 ∨ g = gX 1 ∨ g = gY 0 ∨ g = gY 1) : g ^ 3 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := gens_pow_three
  rcases hg with rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3]

theorem stable_R3 : ∀ g ∈ R3, ∀ s ∈ Sset, g • s ∈ Sset ∧ g⁻¹ • s ∈ Sset := by
  intro g hg
  have hg' := R3_le_closure hg
  clear hg
  induction hg' using Subgroup.closure_induction with
  | mem x hx =>
    have hx' : x = gX 0 ∨ x = gX 1 ∨ x = gY 0 ∨ x = gY 1 := by simpa using hx
    intro s hs
    refine ⟨stable_gens hx' s hs, ?_⟩
    rw [inv_eq_sq (pow_three_gens hx'), pow_two, mul_smul]
    exact stable_gens hx' _ (stable_gens hx' s hs)
  | one => intro s hs; simpa using hs
  | mul x y _ _ hx hy =>
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [mul_smul]; exact (hx _ (hy s hs).1).1
    · rw [mul_inv_rev, mul_smul]; exact (hy _ (hx s hs).2).2
  | inv x _ hx =>
    intro s hs
    exact ⟨(hx s hs).2, by simpa using (hx s hs).1⟩

end CFSG.LeanEval.Ore.G2S
