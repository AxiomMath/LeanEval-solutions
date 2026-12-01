module

public import LeanEval.Ore.Sporadic.HeC.Gen
public import LeanEval.Ore.Sporadic.HeC.Lab

/-!
# He: the hook for the class data

`ore_J_of_data`: `ore_v2_gen` instantiated with the He model (`DH` = path data of the trees `HD`, `labH`, `posH`,
`labH_inv`, `base_Gp`, `cover_Gp`, `posC`, `card_Gp`).  The final file only supplies the per-class data
`cs xs ys ordv frc FXf A` and the kernel-checked Boolean facts (`hcls`, `hpair`, `hsum`, ...).
-/

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.He

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the path data of the He chain -/
@[expose] noncomputable def DH : PathData 2058 5 Gp := pathDataOfTrees HD HD_facts

theorem ore_Gp_of_data {K : ℕ} (cs xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (frc : Fin K → ℕ → Option (ℕ × ℕ))
    (A : Fin K → ℕ → List ℕ) (ordv : Fin K → ℕ)
    (hvc : ∀ k, DH.Valid (cs k)) (hvx : ∀ k, DH.Valid (xs k)) (hvy : ∀ k, DH.Valid (ys k))
    (hbase : ∀ k, ∀ j < 5, DH.ev (cs k) j = DH.ev (commCode (xs k) (ys k)) j)
    (hne : ∀ k, ∃ p < 2058, DH.ev (cs k) p ≠ p)
    (hord : ∀ k, 0 < ordv k ∧ (∀ j < 5, (fun z => DH.ev (cs k) z)^[ordv k] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList (ordv k),
        ∃ j < 5, (fun z => DH.ev (cs k) z)^[ordv k / p] j ≠ j)
    (hfrc : ∀ k, ∀ i < 5, ∀ e j, frc k i = some (e, j) →
      j < i ∧ app (DH.perm (cs k) ^ e) j = i)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 2058) ∧
      (∀ y ∈ fp.2, y < 2058) ∧
      (∀ y < 2058, (y ∈ fp.1 ↔ app (DH.perm (cs j) ^ e) y = y)) ∧
      (∀ y < 2058, (y ∈ fp.2 ↔ app (DH.perm (cs k) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < 5, ∀ t ∈ forcedTs DH (cs k) (frc k) posH i [],
      DH.ev t i ∈ A k i ∨
      (cfgG DH labH posH ord FXs (FXf k k) (frc k) (cs k) (cs k)).condK i [] t = false ∨
      (cfgG DH labH posH ord FXs (FXf k k) (frc k) (cs k) (cs k)).sub (5 - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k → ordv j ≠ ordv k ∨
      (∃ e c, cntG DH labH (cs j) e c ≠ cntG DH labH (cs k) e c) ∨
      (cfgG DH labH posH ord FXs (FXf j k) (frc j) (cs j) (cs k)).sub 5 0 [] = 0)
    (hsum : 4030387200 ≤ 1 + ∑ k : Fin K, 4030387200 / Nprod (A k) 0 5) :
    commutatorSet Gp = Set.univ :=
  ore_v2_gen (n := 2058) (m := 5) DH labH posH (by norm_num) labH_inv base_Gp cover_Gp posC card_Gp
    cs xs ys ord FXs FXf frc A ordv hvc hvx hvy hbase hne hord hfrc hFX hcls hpair hsum

theorem ore_J_of_data {K : ℕ} (cs xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (frc : Fin K → ℕ → Option (ℕ × ℕ))
    (A : Fin K → ℕ → List ℕ) (ordv : Fin K → ℕ)
    (hvc : ∀ k, DH.Valid (cs k)) (hvx : ∀ k, DH.Valid (xs k)) (hvy : ∀ k, DH.Valid (ys k))
    (hbase : ∀ k, ∀ j < 5, DH.ev (cs k) j = DH.ev (commCode (xs k) (ys k)) j)
    (hne : ∀ k, ∃ p < 2058, DH.ev (cs k) p ≠ p)
    (hord : ∀ k, 0 < ordv k ∧ (∀ j < 5, (fun z => DH.ev (cs k) z)^[ordv k] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList (ordv k),
        ∃ j < 5, (fun z => DH.ev (cs k) z)^[ordv k / p] j ≠ j)
    (hfrc : ∀ k, ∀ i < 5, ∀ e j, frc k i = some (e, j) →
      j < i ∧ app (DH.perm (cs k) ^ e) j = i)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 2058) ∧
      (∀ y ∈ fp.2, y < 2058) ∧
      (∀ y < 2058, (y ∈ fp.1 ↔ app (DH.perm (cs j) ^ e) y = y)) ∧
      (∀ y < 2058, (y ∈ fp.2 ↔ app (DH.perm (cs k) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < 5, ∀ t ∈ forcedTs DH (cs k) (frc k) posH i [],
      DH.ev t i ∈ A k i ∨
      (cfgG DH labH posH ord FXs (FXf k k) (frc k) (cs k) (cs k)).condK i [] t = false ∨
      (cfgG DH labH posH ord FXs (FXf k k) (frc k) (cs k) (cs k)).sub (5 - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k → ordv j ≠ ordv k ∨
      (∃ e c, cntG DH labH (cs j) e c ≠ cntG DH labH (cs k) e c) ∨
      (cfgG DH labH posH ord FXs (FXf j k) (frc j) (cs j) (cs k)).sub 5 0 [] = 0)
    (hsum : 4030387200 ≤ 1 + ∑ k : Fin K, 4030387200 / Nprod (A k) 0 5) :
    commutatorSet J = Set.univ :=
  ore_J_of_Gp (ore_Gp_of_data cs xs ys ord FXs FXf frc A ordv hvc hvx hvy hbase hne hord hfrc hFX
    hcls hpair hsum)

end CFSG.LeanEval.Ore.HeC
