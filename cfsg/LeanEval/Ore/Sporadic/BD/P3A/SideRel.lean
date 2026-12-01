module

public import LeanEval.Ore.Sporadic.BD.P3A.SideDefs
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.BD.P3A.Struct
public import LeanEval.Ore.Sporadic.B.P3A.SrRF
public import LeanEval.Ore.Sporadic.B.P3A.SrUF

/-!
# P3A: the Fi22-presentation facts for `C = regS 110`, `D = regS 161` (open)
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000 in
theorem relSpecs_eq_gRel : CFSG.LeanEval.Ore.P3A.relSpecs = CFSG.LeanEval.Ore.P3AG.gRel := by
  decide +kernel

theorem wp_word0 {G : Type*} [Group G] (x y : G) : wordProd (img2 x y) [(0, true)] = x := by
  simp [wordProd, img2]

theorem wp_word010 {G : Type*} [Group G] (x y : G) :
    wordProd (img2 x y) [(0, true), (1, true), (0, true)] = x * y * x := by
  simp [wordProd, img2, mul_assoc]

set_option maxRecDepth 100000 in
/-- The relators of `fi22Presentation` and the four conjugation identities hold for
`C = regS 110`, `D = regS 161` (kernel-checked strip certificates of `B/P3A/Sr*`). -/
theorem side_rel : RelFacts (regS 110) (regS 161) := by
  have hC : regS 110 = CFSG.LeanEval.Ore.P3AGR.gC := rfl
  have hD : regS 161 = CFSG.LeanEval.Ore.P3AGR.gD := rfl
  have hB : wordProd (img2 (regS 110) (regS 161)) Bw = CFSG.LeanEval.Ore.P3AGR.gB := rfl
  have hw3 : u3w = CFSG.LeanEval.Ore.P3AG.gU3 := by decide +kernel
  have hw4 : u4w = CFSG.LeanEval.Ore.P3AG.gU4 := by decide +kernel
  have hrel : ∀ s ∈ CFSG.LeanEval.Ore.P3AG.gRel,
      (wordProd (img2 CFSG.LeanEval.Ore.P3AGR.gC CFSG.LeanEval.Ore.P3AGR.gB) s.1) ^ s.2 = 1 :=
    CFSG.LeanEval.Ore.P3AGR.relBlocks_hold
  have hC2 : CFSG.LeanEval.Ore.P3AGR.gC ^ 2 = 1 := by
    have := CFSG.LeanEval.Ore.P3AGR.rel_0
    rwa [show CFSG.LeanEval.Ore.P3AG.gRB0 = [(0, true)] from rfl, wp_word0] at this
  have hCi : CFSG.LeanEval.Ore.P3AGR.gC⁻¹ = CFSG.LeanEval.Ore.P3AGR.gC :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hC2)
  unfold RelFacts
  rw [hB, hC, hD]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [CFSG.KD.OrdFi22.rels_eq, rels_expand, List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    rw [relSpecs_eq_gRel] at hs
    unfold expandRel
    rw [wordProd_pow_flatten]
    exact hrel s hs
  · rw [hCi, wp_word0, ← sq, hC2, one_mul]
  · rw [hCi, wp_word010]
  · rw [hw3]; exact CFSG.LeanEval.Ore.P3AGR.conj_u3
  · rw [hw4]; exact CFSG.LeanEval.Ore.P3AGR.conj_u4

end CFSG.HardMathSupport.Dickson.I271
