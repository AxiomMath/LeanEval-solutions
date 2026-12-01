module

public import LeanEval.Ore.Sporadic.Fi23.BigWitData
public import LeanEval.Ore.Sporadic.Fi23.BigFinal
public import LeanEval.Ore.Sporadic.CertKitBig.Split

/-!
# Fi23 assembly (Fi23-D): `commutatorSet J = univ` from the CertKitBig certificate

`fi23_ore_asm A hcls hpair hsum` feeds the witness data `Wit.{cs,xs,ys,ordv,frc}` (97 non-identity classes,
all kernel-checked in `BigWitData.lean`) into `fi23_ore_v2`.  The remaining inputs are the per-class
search checks:

* `A k i`: exact orbit lists of the centraliser at level `i` (levels files);
* `HclsAt A k i`: the level-`i` candidate pruning of class `k` (`hcls`);
* `PairAt j k`: non-conjugacy of the representatives `j < k` (order, label count, or search);
* `hsum`: `|J| ≤ 1 + Σ_k |J| / Nprod (A k) 0 6`.

The search configuration parameters are `Asm.ordP` (number of exponents) and `Asm.FXsP` (fixed-point profile bits;
`FX = []`, i.e. no profile pruning).  `Asm.cfgK k` / `Asm.cfgP j k` are the configurations of the checks;
`hclsAt_of_chunks` and `pairAt_of_chunks` turn chunked Boolean checks (`CertKitBig/Split.lean`) into the Props.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23

namespace Asm

open Wit

/-- number of exponents `e < ordP` tested by the pair-label conditions -/
@[expose] def ordP : ℕ := 60
/-- bits per label in the profile power sums (`FX = []`: no profile pruning) -/
@[expose] def FXsP : ℕ := 0

/-- the configuration of the `hcls` check of class `k` -/
@[expose] def cfgK (k : Fin 97) : Cfg 31671 6 (List PA) :=
  Fi23Tab.fast.cfgF ordP FXsP [] (frc k) (cs k) (cs k)

/-- the configuration of the pair check `(j, k)` -/
@[expose] def cfgP (j k : Fin 97) : Cfg 31671 6 (List PA) :=
  Fi23Tab.fast.cfgF ordP FXsP [] (frc j) (cs j) (cs k)

/-- `hcls` of class `k` at level `i` -/
@[expose] def HclsAt (A : Fin 97 → ℕ → List ℕ) (k : Fin 97) (i : ℕ) : Prop :=
  ∀ t ∈ forcedTs Fi23Tab.fast.path (cs k) (frc k) Fi23Tab.fast.pos i [],
    Fi23Tab.fast.path.ev t i ∈ A k i ∨ (cfgK k).condK i [] t = false ∨ (cfgK k).sub (6 - 1 - i) (i + 1) t = 0

/-- pair non-conjugacy certificate of `(j, k)` -/
@[expose] def PairAt (j k : Fin 97) : Prop :=
  ordv j ≠ ordv k ∨ (∃ e c, Fi23Tab.fast.cntF (cs j) e c ≠ Fi23Tab.fast.cntF (cs k) e c) ∨
    (cfgP j k).sub 6 0 [] = 0

/-- the centraliser-orbit class sum -/
@[expose] def SumOK (A : Fin 97 → ℕ → List ℕ) : Prop :=
  4089470473293004800 ≤ 1 + ∑ k : Fin 97, 4089470473293004800 / Nprod (A k) 0 6

/-- The class-membership certificate `HclsAt A k i` follows from checking the scan test on consecutive chunks of length `s` of the candidate list. -/
theorem hclsAt_of_chunks (A : Fin 97 → ℕ → List ℕ) (k : Fin 97) (i s : ℕ) (hs : 0 < s)
    (h : ∀ j, ((((cfgK k).Ts i (cfgK k).E.idC).drop (s * j)).take s).all ((cfgK k).clsT (A k) i) = true) :
    HclsAt A k i := by
  intro t ht
  exact (cfgK k).hcls_of_chunks (A k) i s hs h t ht

/-- The pair certificate `PairAt j k` follows from checking, chunk by chunk, that the candidate search for the pair yields no solutions. -/
theorem pairAt_of_chunks (j k : Fin 97) (s : ℕ) (hs : 0 < s)
    (h : ∀ c, ((((cfgP j k).Ts 0 []).drop (s * c)).take s).all
      (fun t => (cfgP j k).subT 5 0 [] t == 0) = true) : PairAt j k :=
  Or.inr (Or.inr ((cfgP j k).sub_zero_of_chunks 5 0 [] s hs h))

/-- The fixed-point-set side condition holds vacuously for the empty list of fixed-point data. -/
theorem hFX0 : ∀ j k : Fin 97, ∀ fp ∈ ([] : List (List ℕ × List ℕ)), ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧
    (∀ y ∈ fp.1, y < 31671) ∧ (∀ y ∈ fp.2, y < 31671) ∧
    (∀ y < 31671, (y ∈ fp.1 ↔ app (Fi23Tab.fast.path.perm (cs j) ^ e) y = y)) ∧
    (∀ y < 31671, (y ∈ fp.2 ↔ app (Fi23Tab.fast.path.perm (cs k) ^ e) y = y)) :=
  fun _ _ fp hfp => absurd hfp (List.not_mem_nil)

/-- **Fi23 assembly.** -/
theorem fi23_ore_asm (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, ∀ i < 6, HclsAt A k i)
    (hpair : ∀ j k : Fin 97, j < k → PairAt j k) (hsum : SumOK A) :
    commutatorSet J = Set.univ :=
  fi23_ore_v2 Fi23Tab.fast cs xs ys ordP FXsP (fun _ _ => []) frc A ordv hvc hvx hvy hbase hne hord
    hfrc hFX0 hcls hpair hsum

end Asm

end CFSG.LeanEval.Ore.Fi23S
