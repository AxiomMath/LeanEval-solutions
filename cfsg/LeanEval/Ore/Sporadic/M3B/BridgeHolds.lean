module

public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.M3B.Words2
public import LeanEval.Ore.Sporadic.M3B.WordBridge.Link
public import LeanEval.Ore.Sporadic.M3B.IdBr.Main

/-!
# M3B: `Bridge` holds

`WordBridge` (ff3ac25c) proves `gw tbX = gw ntbX` for positive native words `ntbX`; `IdBr` (kd_run) proves
`wordLin ntbX = wordLin XN` for the native words used by `Words`/`Words2` (b1N b2N tN, all twelve `qN i`,
and `bi1N` against `ntbB1i`).  Together: `bridge_holds : Bridge`, and `gw (tbQ i) = gw (qN i)` for all twelve `i`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B

set_option maxRecDepth 100000

/-- conjunct `k` of `IdBr.idbr_eq`, as an equality of `gw` -/
theorem gwk (k : ℕ) (hk : k < 16) :
    gw (IdBr.pp.getD k ([], [])).1 = gw (IdBr.pp.getD k ([], [])).2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := IdBr.idbr_eq
  interval_cases k
  exacts [Subtype.ext h0, Subtype.ext h1, Subtype.ext h2, Subtype.ext h3, Subtype.ext h4, Subtype.ext h5,
    Subtype.ext h6, Subtype.ext h7, Subtype.ext h8, Subtype.ext h9, Subtype.ext h10, Subtype.ext h11,
    Subtype.ext h12, Subtype.ext h13, Subtype.ext h14, Subtype.ext h15]

theorem gw_ntbB1_b1N : gw WordBridge.ntbB1 = gw b1N := gwk 0 (by norm_num)
theorem gw_ntbB2_b2N : gw WordBridge.ntbB2 = gw b2N := gwk 1 (by norm_num)
theorem gw_ntbW_tN : gw WordBridge.ntbW = gw tN := gwk 2 (by norm_num)
theorem gw_ntbB1i_bi1N : gw WordBridge.ntbB1i = gw bi1N := gwk 15 (by norm_num)

/-- all twelve `tbQ i` against the native words `qN i` -/
theorem gw_tbQ_qN (i : Fin 12) : gw (tbQ i) = gw (qN i) := by
  have h := WordBridge.gw_tbQ i
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact h.trans (gwk 3 (by norm_num))
  · exact h.trans (gwk 4 (by norm_num))
  · exact h.trans (gwk 5 (by norm_num))
  · exact h.trans (gwk 6 (by norm_num))
  · exact h.trans (gwk 7 (by norm_num))
  · exact h.trans (gwk 8 (by norm_num))
  · exact h.trans (gwk 9 (by norm_num))
  · exact h.trans (gwk 10 (by norm_num))
  · exact h.trans (gwk 11 (by norm_num))
  · exact h.trans (gwk 12 (by norm_num))
  · exact h.trans (gwk 13 (by norm_num))
  · exact h.trans (gwk 14 (by norm_num))

/-- **`Bridge` holds** -/
theorem bridge_holds : Bridge where
  b1 := WordBridge.gw_tbB1.trans gw_ntbB1_b1N
  b2 := WordBridge.gw_tbB2.trans gw_ntbB2_b2N
  t := WordBridge.gw_tbW.trans gw_ntbW_tN
  q := gw_tbQ_qN

/-- `gw bi1N = (gw tbB1)⁻¹` -/
theorem gw_bi1N : gw bi1N = (gw tbB1)⁻¹ :=
  gw_ntbB1i_bi1N.symm.trans WordBridge.gw_tbB1_inv

end CFSG.LeanEval.Ore.M3B
