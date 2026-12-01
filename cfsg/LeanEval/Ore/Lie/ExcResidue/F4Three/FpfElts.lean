module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.FpfSrc
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_c0
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_c1
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_c2
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_p0g
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_p1g
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.Src_a_p2g

/-!
# F4(3), Levi a: the three sources of the cover table, and their partners

Sources `(a, b_k)` with `a = [[0,0,1],[2,0,0],[1,2,1]]` and
`b_0 = [[2,0],[1,2]]`, `b_1 = [[2,1],[1,1]]`, `b_2 = [[1,2],[2,0]]` (spike @bc51fee9 / cover table).
`fpf_lit`: each source is fpf on `U⁻`, and for every option `opt` its partner (`c⁻¹`, resp.
`thetaW c⁻¹`) is fpf on `U`.  All from the layer certificates `F4Tab.hgrW_a_*`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.RM.F4TabOld

theorem srcW_c0_elt : srcW_c0.elt = (litA, litB0) := by decide +kernel
theorem srcW_c1_elt : srcW_c1.elt = (litA, litB1) := by decide +kernel
theorem srcW_c2_elt : srcW_c2.elt = (litA, litB2) := by decide +kernel
theorem srcW_p0g_elt : srcW_p0g.elt = partner true (litA, litB0) := by decide +kernel
theorem srcW_p1g_elt : srcW_p1g.elt = partner true (litA, litB1) := by decide +kernel
theorem srcW_p2g_elt : srcW_p2g.elt = partner true (litA, litB2) := by decide +kernel

section
variable {π : LGrp →* ModGL Tag.F4 F3} (hN : NormG1 (π.comp incG1))
  (hz : π zL = torusElt Tag.F4 F3 2 (-1))
  (hL : ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1))

include hN hz hL in
theorem fpf_pair (c : LGrp) (s p : SrcW) (hs : s.elt = c) (hp : p.elt = partner true c)
    (hgs : Hgr_a s.word) (hgp : Hgr_a p.word) :
    (∀ y ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1), π c * y = y * π c → y = 1) ∧
    ∀ opt : Bool, ∀ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π (partner opt c) * y = y * π (partner opt c) → y = 1 := by
  obtain ⟨hsP, hsO⟩ := fpf_srcW_norm hN hz hL s hgs
  obtain ⟨hpP, -⟩ := fpf_srcW_norm hN hz hL p hgp
  rw [hs] at hsP hsO
  rw [hp] at hpP
  refine ⟨hsO, fun opt => ?_⟩
  cases opt
  · have := fpf_inv_of hsP
    simpa [partner, map_inv] using this
  · simpa [partner] using hpP

include hN hz hL in
/-- The three sources of the F4(3) cover table: fpf on `U⁻`, and both partners fpf on `U`. -/
theorem fpf_lit (c : LGrp)
    (hc : c = (litA, litB0) ∨ c = (litA, litB1) ∨ c = (litA, litB2)) :
    (∀ y ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1), π c * y = y * π c → y = 1) ∧
    ∀ opt : Bool, ∀ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π (partner opt c) * y = y * π (partner opt c) → y = 1 := by
  rcases hc with rfl | rfl | rfl
  · exact fpf_pair hN hz hL _ srcW_c0 srcW_p0g srcW_c0_elt srcW_p0g_elt hgrW_a_c0 hgrW_a_p0g
  · exact fpf_pair hN hz hL _ srcW_c1 srcW_p1g srcW_c1_elt srcW_p1g_elt hgrW_a_c1 hgrW_a_p1g
  · exact fpf_pair hN hz hL _ srcW_c2 srcW_p2g srcW_c2_elt srcW_p2g_elt hgrW_a_c2 hgrW_a_p2g
end

end CFSG.LeanEval.Ore.ExcResidue.F4Three
