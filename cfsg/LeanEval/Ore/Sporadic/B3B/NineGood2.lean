module

public import LeanEval.Ore.Sporadic.B3B.NineGood

/-!
# 9-layer: soundness of the `GoodP` certificates
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem goodC_sound {s B : S} {sD BD : Dg} (hs : RepS sD s) (hB : RepS BD B) {r : Vl} (hr : WFv r)
    {c : GCert} (h : goodC sD BD r c = true) : GoodP Wset (modOf r s) (modOf r (s * B)) := by
  have hAB : RepS (mulD sD (packRows BD)) (s * B) := RepS_mul hs hB
  cases c with
  | kap =>
    right; left
    simp only [goodC, beq_iff_eq] at h
    rw [kappa_toVec hs hr, h]; rfl
  | cov j x =>
    left
    simp only [goodC] at h
    cases hj : JT[j]? with
    | none => simp [hj] at h
    | some e =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hx, h1⟩, h2⟩ := h
      have hmem : e ∈ JT := List.mem_of_getElem? hj
      have hJ := JT_rep e hmem
      set Jelt : S := wordS e.2 * j0bar * (wordS e.2)⁻¹ with hJdef
      have hmx := mv_sound hJ.1 hx
      have hw' := vsub_sound hx hmx.1
      refine ⟨modOf x (wordS e.2), ?_⟩
      rw [conj_modOf x (wordS e.2) Jelt hJdef]
      have hwJ : (⟨toVec x - act Jelt (toVec x), Jelt⟩ : Mod) = modOf (vsub x (mv e.1 x)) Jelt := by
        apply Mod.ext'
        · show toVec x - act Jelt (toVec x) = toVec (vsub x (mv e.1 x))
          rw [hw'.2, act_toVec hJ hx]
        · rfl
      rw [hwJ]
      show modOf r (s * B) * modOf (vsub x (mv e.1 x)) Jelt = modOf (vsub x (mv e.1 x)) Jelt * modOf r (s * B)
      rw [mul_modOf hAB hr hw'.1, mul_modOf hJ hw'.1 hr]
      have hS : s * B * Jelt = Jelt * (s * B) := by
        have a1 := RepS_mul hAB hJ
        rw [h1] at a1
        exact RepS_unique a1 (RepS_mul hJ hAB)
      exact modOf_eq h2 hS
  | wd wi inv w x =>
    right; right
    simp only [goodC] at h
    cases hw : WT[wi]? with
    | none => simp [hw] at h
    | some e =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hx, h⟩ := h
      obtain ⟨-, haW, hWmem⟩ := WT_get hw
      have hM := RepS_word w
      set M : S := wordS w with hMdef
      set Wel : Mod := modOf e.1 (wordS e.2.1) with hWel
      have hmx : modOf x M * modOf r (s * B) = modOf (vadd x (mv (evalW idD w) r)) (M * (s * B)) :=
        mul_modOf hM hx hr _
      have hWm : Wel * modOf x M = modOf (vadd e.1 (mv e.2.2 x)) (wordS e.2.1 * M) :=
        mul_modOf haW (WT_get hw).1 hx _
      by_cases hinv : inv = true
      · subst hinv
        simp only [if_true, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        right
        refine ⟨modOf x M, ?_⟩
        have hAWM : RepS (mulD e.2.2 (packRows (evalW idD w))) (wordS e.2.1 * M) := RepS_mul haW hM
        have hWmx : Wel * modOf x M * modOf r (s * B) = modOf x M := by
          rw [hWm, mul_modOf hAWM ((vadd_sound (WT_get hw).1 (mv_sound haW.1 hx).1).1) hr]
          apply modOf_eq h2
          have a1 := RepS_mul hAWM hAB
          rw [h1] at a1
          exact RepS_unique a1 hM
        have : Wel * modOf x M = modOf x M * (modOf r (s * B))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq]; exact hWmx
        have e2 : modOf x M * (modOf r (s * B))⁻¹ * (modOf x M)⁻¹ = Wel := by
          rw [← this]; simp
        rw [mul_assoc, show (modOf x M)⁻¹ = (modOf x M)⁻¹ from rfl] at e2
        simpa [mul_assoc] using (e2 ▸ hWmem : _)
      · have hinv' : inv = false := by simpa using hinv
        subst hinv'
        simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        left
        refine ⟨modOf x M, ?_⟩
        have hmxW : modOf x M * modOf r (s * B) = Wel * modOf x M := by
          rw [hmx, hWm]
          apply modOf_eq h2
          have a1 := RepS_mul hM hAB
          rw [h1] at a1
          exact RepS_unique a1 (RepS_mul haW hM)
        have : modOf x M * modOf r (s * B) * (modOf x M)⁻¹ = Wel := by
          rw [hmxW]; simp
        rw [this]; exact hWmem

end CFSG.LeanEval.Ore.B3B
