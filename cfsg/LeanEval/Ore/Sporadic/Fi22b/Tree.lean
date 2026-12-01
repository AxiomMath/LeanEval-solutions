module

public import LeanEval.Ore.Sporadic.Fi22b.Chain

/-!
# Fi22: the corpus transversals (`Fi22PC.TR/TRI`) as group elements
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor
  CFSG.Certificates.ChainArrays

theorem hbl : ∀ t < 6, fi22BaseArr[t]! < 3510 := by decide

theorem baseArr_get (t : ℕ) (ht : t < 6) : fi22BaseArr[t]! = bpL t := by
  interval_cases t <;> decide

theorem base_val (fi : Fin fi22Chain.baseCount) :
    ((fi22Chain.base.get fi : Fin 3510) : ℕ) = bpL fi.val := by
  rw [fi22ChainArrays.base_val fi, baseArr_get fi.val fi.2]

theorem bpt_eq (j : ℕ) (hj : j < 6) : dg Fi22PC.BP j = bpL j := by
  have := Fi22X.bindsP.2.2.2.2.2.2 j hj
  rw [baseArr_get j hj] at this
  exact this.symm

set_option maxRecDepth 100000 in
theorem tree_fact (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < rcnt (Fi22PC.LR i)) :
    ∃ τ ∈ fi22P, PR (Fi22PC.TR (roff 3510 (3510 * 12) (Fi22PC.LR i) + k)) τ ∧
      PR (Fi22PC.TRI (roff 3510 (3510 * 12) (Fi22PC.LR i) + k)) τ⁻¹ ∧
      (∀ j < i, app τ (bpL j) = bpL j) ∧
      app τ (bpL i) = rpt 12 (mask 12) (Fi22PC.LR i) k := by
  obtain ⟨A, hpr⟩ := agree_levelK Fi22X.bindsP Fi22X.permP hbl hi (Fi22PC.hl i hi)
  have hi' : i < fi22Chain.baseCount := hi
  have hk' : k < (lev 3510 fi22StrongArrs fi22BaseArr i).pts.size := A.cnt ▸ hk
  have hTK : permOfArr 3510 (unpack 3510 12 (Fi22PC.TR (roff 3510 (3510 * 12) (Fi22PC.LR i) + k)))
      = levT 3510 fi22StrongArrs fi22BaseArr i k :=
    Rep.unique (A.tr k hk').1 (fi22ChainArrays.rep_levT hF hi' hk')
  have trans := fi22ChainArrays.transversal_of_lt hF hi' hk'
  obtain ⟨hmem, hfix, himg⟩ := fi22Chain.transversal_sound ⟨i, hi'⟩ _ _ trans
  have hlv := (mem_level_iff i hi.le _).1 hmem
  have h2 : ((fi22Chain.base.get ⟨i, hi'⟩ : Fin 3510)) = ⟨bpL i, bpL_lt i hi⟩ :=
    Fin.ext (base_val ⟨i, hi'⟩)
  have h1 := congrArg Fin.val himg
  rw [fi22ChainArrays.levPts_val hF hi' hk', h2] at h1
  have hpr' := hpr k hk
  generalize permOfArr 3510 (unpack 3510 12 (Fi22PC.TR (roff 3510 (3510 * 12) (Fi22PC.LR i) + k)))
    = τ at hTK hpr'
  subst hTK
  refine ⟨_, hlv.1, hpr'.1, hpr'.2, hlv.2, ?_⟩
  rw [A.pt k hk']
  simpa [app, bpL_lt i hi] using h1

set_option maxRecDepth 100000 in
theorem cover_fact (i : ℕ) (hi : i < 6) (x : P) (hx : x ∈ fi22P)
    (hfix : ∀ j < i, app x (bpL j) = bpL j) :
    ∃ k < rcnt (Fi22PC.LR i), rpt 12 (mask 12) (Fi22PC.LR i) k = app x (bpL i) := by
  obtain ⟨A, -⟩ := agree_levelK Fi22X.bindsP Fi22X.permP hbl hi (Fi22PC.hl i hi)
  have hi' : i < fi22Chain.baseCount := hi
  have hb : ((fi22Chain.base.get ⟨i, hi'⟩ : Fin 3510)) = ⟨bpL i, bpL_lt i hi⟩ :=
    Fin.ext (base_val ⟨i, hi'⟩)
  have hxl : x ∈ fi22Chain.levelSubgroup i := (mem_level_iff i hi.le x).2 ⟨hx, hfix⟩
  set z : Fin 3510 := x ⟨bpL i, bpL_lt i hi⟩ with hz
  have hzO : z ∈ fi22Chain.orbitPoints ⟨i, hi'⟩ := by
    rw [fi22Chain.orbitPoints_eq_orbit]
    exact MulAction.mem_orbit_iff.2 ⟨⟨x, hxl⟩, by simp [hz, hb]⟩
  obtain ⟨t, ht, -⟩ := fi22Chain.orbitPoint_transversal ⟨i, hi'⟩ z hzO
  have hpos : (lev 3510 fi22StrongArrs fi22BaseArr i).pos[(z : ℕ)]! <
      (lev 3510 fi22StrongArrs fi22BaseArr i).pts.size := by
    by_contra hcon
    have := fi22ChainArrays.transversal_eq_none hF hi' hcon
    exact absurd ht (by simp [RawSchreierDatum.transversal?, this])
  have F := fi22ChainArrays.levelFacts hF hi'
  refine ⟨(lev 3510 fi22StrongArrs fi22BaseArr i).pos[(z : ℕ)]!, A.cnt ▸ hpos, ?_⟩
  rw [A.pt _ hpos, F.pts_pos _ z.2 hpos]
  simp [hz, app, bpL_lt i hi]


set_option maxRecDepth 100000 in
theorem pos_fact (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < rcnt (Fi22PC.LR i)) :
    rpos 12 (mask 12) (3510 * 12) (Fi22PC.LR i) (rpt 12 (mask 12) (Fi22PC.LR i) k) = k := by
  obtain ⟨A, -⟩ := agree_levelK Fi22X.bindsP Fi22X.permP hbl hi (Fi22PC.hl i hi)
  have hi' : i < fi22Chain.baseCount := hi
  have hk' : k < (lev 3510 fi22StrongArrs fi22BaseArr i).pts.size := A.cnt ▸ hk
  have F := fi22ChainArrays.levelFacts hF hi'
  have hlt := F.pts_lt k hk'
  rw [A.pt k hk', A.posE _ hlt (by rw [F.pos_pts k hk']; exact hk'), F.pos_pts k hk']

end CFSG.LeanEval.Ore.Fi22S
