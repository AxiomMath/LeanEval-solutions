module

public import LeanEval.Ore.Sporadic.HeC.Fin.Glue
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K0
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K1
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K2
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K3
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K4
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K5
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K6
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K7
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K8
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K9
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K10
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K11
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K12
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K13
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K14
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K15
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K16
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K17
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K18
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K19
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K20
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K21
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K22
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K23
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K24
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K25
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K26
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K27
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K28
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K29
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K30
public import LeanEval.Ore.Sporadic.HeC.Fin.K.K31
public import LeanEval.Ore.Sporadic.HeC.FinalLem
public import LeanEval.Ore.Sporadic.HeC.Cls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

theorem pre_all : ∀ k : Fin 32, PreB k.1 = true := by
  intro k
  fin_cases k
  · exact pre0
  · exact pre1
  · exact pre2
  · exact pre3
  · exact pre4
  · exact pre5
  · exact pre6
  · exact pre7
  · exact pre8
  · exact pre9
  · exact pre10
  · exact pre11
  · exact pre12
  · exact pre13
  · exact pre14
  · exact pre15
  · exact pre16
  · exact pre17
  · exact pre18
  · exact pre19
  · exact pre20
  · exact pre21
  · exact pre22
  · exact pre23
  · exact pre24
  · exact pre25
  · exact pre26
  · exact pre27
  · exact pre28
  · exact pre29
  · exact pre30
  · exact pre31

theorem hcls_all : ∀ k : Fin 32, ∀ i < 5, ∀ t ∈ forcedTs DH (csN k.1) (frcN k.1) posH i [],
    okT (cfgP k.1 k.1) (AN k.1 i) i t = true := by
  intro k
  fin_cases k
  · exact hcls0
  · exact hcls1
  · exact hcls2
  · exact hcls3
  · exact hcls4
  · exact hcls5
  · exact hcls6
  · exact hcls7
  · exact hcls8
  · exact hcls9
  · exact hcls10
  · exact hcls11
  · exact hcls12
  · exact hcls13
  · exact hcls14
  · exact hcls15
  · exact hcls16
  · exact hcls17
  · exact hcls18
  · exact hcls19
  · exact hcls20
  · exact hcls21
  · exact hcls22
  · exact hcls23
  · exact hcls24
  · exact hcls25
  · exact hcls26
  · exact hcls27
  · exact hcls28
  · exact hcls29
  · exact hcls30
  · exact hcls31

open CFSG.Sporadic.He

theorem hvcF (k : Fin 32) : DH.Valid (csN k.1) := valid_of_validB (PreB_spec (pre_all k)).1
theorem hvxF (k : Fin 32) : DH.Valid (xsN k.1) := valid_of_validB (PreB_spec (pre_all k)).2.1
theorem hvyF (k : Fin 32) : DH.Valid (ysN k.1) := valid_of_validB (PreB_spec (pre_all k)).2.2.1

theorem hbaseF (k : Fin 32) : ∀ j < 5, DH.ev (csN k.1) j = DH.ev (commCode (xsN k.1) (ysN k.1)) j :=
  base_of_baseB (PreB_spec (pre_all k)).2.2.2.1

theorem hneF (k : Fin 32) : ∃ p < 2058, DH.ev (csN k.1) p ≠ p :=
  ne_of_neB (PreB_spec (pre_all k)).2.2.2.2.1

theorem hordF (k : Fin 32) : 0 < ordN k.1 ∧ (∀ j < 5, (fun z => DH.ev (csN k.1) z)^[ordN k.1] j = j) ∧
    ∀ p ∈ Nat.primeFactorsList (ordN k.1),
      ∃ j < 5, (fun z => DH.ev (csN k.1) z)^[ordN k.1 / p] j ≠ j :=
  ord_of_ordB (PreB_spec (pre_all k)).2.2.2.2.2.1

theorem hfrcF : ∀ k : Fin 32, ∀ i < 5, ∀ e j, frcN k.1 i = some (e, j) →
    j < i ∧ app (DH.perm (csN k.1) ^ e) j = i := fun k =>
  hfrc_of_frcB (valid_of_validB (PreB_spec (pre_all k)).1) (by norm_num)
    (PreB_spec (pre_all k)).2.2.2.2.2.2.1

theorem hFXF : ∀ j k : Fin 32, ∀ fp ∈ mkFX (FXN j.1) (FXN k.1), ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧
    (∀ y ∈ fp.1, y < 2058) ∧ (∀ y ∈ fp.2, y < 2058) ∧
    (∀ y < 2058, (y ∈ fp.1 ↔ app (DH.perm (csN j.1) ^ e) y = y)) ∧
    (∀ y < 2058, (y ∈ fp.2 ↔ app (DH.perm (csN k.1) ^ e) y = y)) := fun j k =>
  hFX_of (valid_of_validB (PreB_spec (pre_all j)).1) (valid_of_validB (PreB_spec (pre_all k)).1)
    (PreB_spec (pre_all j)).2.2.2.2.2.2.2 (PreB_spec (pre_all k)).2.2.2.2.2.2.2

theorem hclsF : ∀ k : Fin 32, ∀ i < 5, ∀ t ∈ forcedTs DH (csN k.1) (frcN k.1) posH i [],
    DH.ev t i ∈ AN k.1 i ∨ (cfgP k.1 k.1).condK i [] t = false ∨
      (cfgP k.1 k.1).sub (5 - 1 - i) (i + 1) t = 0 := fun k =>
  hcls_of (cfgP k.1 k.1) (AN k.1) (hcls_all k)

theorem hpairF : ∀ j k : Fin 32, j < k → ordN j.1 ≠ ordN k.1 ∨
    (∃ e c, cntG DH labH (csN j.1) e c ≠ cntG DH labH (csN k.1) e c) ∨
    (cfgP j.1 k.1).sub 5 0 [] = 0 := by
  intro j k hjk
  rcases cover j k hjk with h | ⟨q, hq, h1, h2⟩ | h
  · exact Or.inl h
  · obtain ⟨a, b, e, c⟩ := q
    simp only at h1 h2
    subst h1 h2
    exact Or.inr (Or.inl ⟨e, c, cnt_ok (j.1, k.1, e, c) hq⟩)
  · exact Or.inr (Or.inr (hard_ok (j.1, k.1) h))

theorem hsumF : 4030387200 ≤ 1 + ∑ k : Fin 32, 4030387200 / Nprod (fun i => AN k.1 i) 0 5 := by
  decide +kernel

theorem ore_He_J : commutatorSet J = Set.univ :=
  ore_J_of_data (K := 32) (fun k => csN k.1) (fun k => xsN k.1) (fun k => ysN k.1) ORDG FXSG
    (fun j k => mkFX (FXN j.1) (FXN k.1)) (fun k i => frcN k.1 i) (fun k i => AN k.1 i)
    (fun k => ordN k.1) hvcF hvxF hvyF hbaseF hneF hordF hfrcF hFXF hclsF hpairF hsumF

end CFSG.LeanEval.Ore.HeC
