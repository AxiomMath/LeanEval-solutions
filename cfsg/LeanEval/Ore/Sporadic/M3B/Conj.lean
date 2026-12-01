module

public import LeanEval.Ore.Sporadic.M3B.Words
public import LeanEval.Ore.Sporadic.M3B.Words2
public import LeanEval.Ore.Sporadic.M3B.IdZ.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBLocal
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven

/-!
# M3B P12: the involution `zH0 ∈ H0 = tbL ⊓ C(tbw)` with `ρ zH0 = -1`, conjugate to `xmat`

`zH0 = tbb₂ ^ 33 * Qz` (`Qz ∈ QQ` the word `qWordOf zV 2`), written as a short native word `zN`.  The identities
(kernel-checked by `kd_run`, see `IdZ`) are over native words; the link between the corpus
generators and their native versions is the hypothesis `Bridge` (`M3B/WordBridge`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.YGroups.Y443 CFSG.Monster.AxisCount CFSG.Monster.Generated
  CFSG.Monster.B.Pinned CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.M3B

/-- the corpus generators `tbB1 tbB2 tbW` equal their native versions -/
structure Bridge : Prop where
  b1 : gw tbB1 = gw b1N
  b2 : gw tbB2 = gw b2N
  t : gw tbW = gw tN
  q : ∀ i : Fin 12, gw (tbQ i) = gw (qN i)

/-- the element `zH0 = tbb₂ ^ 33` -/
@[expose] noncomputable def zH0 : Gmat := gw zN

theorem zN_eq : wordLin zN = wordLin (powL 33 b2N ++ qWordOf zV 2) := (IdZ.conjz_eq).1

theorem gw_flatMap_q_mem (hB : Bridge) (v : List ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, a < 12) →
      gw (l.flatMap (fun i => powL (v.getD i 0) (qN i))) ∈ QQ := by
  intro l
  induction l with
  | nil => intro _; simp [gw_nil]
  | cons a l ih =>
    intro h
    have ha : a < 12 := h a List.mem_cons_self
    rw [List.flatMap_cons, gw_append]
    refine QQ.mul_mem (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) ?_
    rw [tb_gw_powL, ← hB.q ⟨a, ha⟩]
    exact QQ.pow_mem (tbq_mem ⟨a, ha⟩) _

theorem gw_qWordOf_mem (hB : Bridge) (v : List ℕ) (c : ℕ) : gw (qWordOf v c) ∈ QQ := by
  unfold qWordOf
  rw [gw_append, tb_gw_powL, ← hB.t]
  exact QQ.mul_mem (QQ.pow_mem tbw_mem _)
    (gw_flatMap_q_mem hB v _ fun a ha => List.mem_range.1 ha)

/-- `zH0 = Qz * tbb₂ ^ 33` with `Qz ∈ QQ` -/
theorem zH0_eq (hB : Bridge) : zH0 = gw (qWordOf zV 2) * tbb₂ ^ 33 := by
  have h : gw zN = gw (powL 33 b2N ++ qWordOf zV 2) := Subtype.ext zN_eq
  rw [zH0, h, gw_append, tb_gw_powL, ← hB.b2]; rfl

theorem zH0_memL (hB : Bridge) : zH0 ∈ tbL := by
  rw [zH0_eq hB]
  exact tbL.mul_mem (QQ_le_tbL (gw_qWordOf_mem hB _ _)) (tbL.pow_mem tbb₂_mem 33)

theorem tbw_eq (hB : Bridge) : tbw = gw tN := hB.t

theorem zH0_comm (hB : Bridge) : zH0 * tbw = tbw * zH0 := by
  have h : wordLin (tN ++ zN) = wordLin (zN ++ tN) := (IdZ.conjz_eq).2.1
  have h' : gw (tN ++ zN) = gw (zN ++ tN) := Subtype.ext h
  rw [gw_append, gw_append] at h'
  rw [tbw_eq hB]; exact h'

theorem zH0_mem (hB : Bridge) : zH0 ∈ tbL ⊓ Subgroup.centralizer ({tbw} : Set Gmat) :=
  Subgroup.mem_inf.2 ⟨zH0_memL hB, by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.1 hh]
    exact (zH0_comm hB).symm⟩

theorem tbYMat_pow : tbYMat ^ 33 = -1 := by decide +kernel

theorem actMat_zH0 (hB : Bridge) : CommData.actMat 3 tbq tbw tbM zH0 = -1 := by
  rw [zH0_eq hB, actMat_mul' (QQ_le_tbL (gw_qWordOf_mem hB _ _)) (tbL.pow_mem tbb₂_mem 33),
    tbCommData.actMat_of_mem (gw_qWordOf_mem hB _ _), actMat_pow' tbb₂_mem, actMat_b₂,
    tbYMat_pow, one_mul]

/-- `ρ zH0 = -1` -/
theorem rho_zH0 (hB : Bridge) :
    ((rhoL ⟨zH0, zH0_memL hB⟩ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = -1 := by
  rw [coe_rhoL]; exact actMat_zH0 hB

theorem gw_xN : gw [Native.Gen.rho (true, 0, 0)] = xGmat :=
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven.gw_tW

/-- the conjugator `hzH0` and the image `tpzH0` of `tbw` -/
@[expose] noncomputable def hzH0 : Gmat := gw hzN
@[expose] noncomputable def tpzH0 : Gmat := gw tpzN

/-- `hzH0 * zH0 = xGmat * hzH0` -/
theorem zH0_conj : hzH0 * zH0 = xGmat * hzH0 := by
  have h : wordLin (zN ++ hzN) = wordLin (hzN ++ [Native.Gen.rho (true, 0, 0)]) :=
    (IdZ.conjz_eq).2.2.1
  have h' : gw (zN ++ hzN) = gw (hzN ++ [Native.Gen.rho (true, 0, 0)]) := Subtype.ext h
  rw [gw_append, gw_append, gw_xN] at h'
  exact h'

/-- `hzH0 * tbw = tpzH0 * hzH0` -/
theorem tpzH0_def (hB : Bridge) : hzH0 * tbw = tpzH0 * hzH0 := by
  have h : wordLin (tN ++ hzN) = wordLin (hzN ++ tpzN) := (IdZ.conjz_eq).2.2.2.1
  have h' : gw (tN ++ hzN) = gw (hzN ++ tpzN) := Subtype.ext h
  rw [gw_append, gw_append] at h'
  rw [tbw_eq hB]; exact h'

/-- `tpzH0` centralizes `xGmat`, i.e. lies in `Hmat` -/
theorem tpzH0_comm : tpzH0 * xGmat = xGmat * tpzH0 := by
  have h : wordLin (tpzN ++ [Native.Gen.rho (true, 0, 0)]) = wordLin ([Native.Gen.rho (true, 0, 0)] ++ tpzN) :=
    (IdZ.conjz_eq).2.2.2.2
  have h' : gw (tpzN ++ [Native.Gen.rho (true, 0, 0)]) = gw ([Native.Gen.rho (true, 0, 0)] ++ tpzN) :=
    Subtype.ext h
  rw [gw_append, gw_append, gw_xN] at h'
  exact h'.symm

end CFSG.LeanEval.Ore.M3B
