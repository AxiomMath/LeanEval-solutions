module

public import LeanEval.Ore.Sporadic.Fi23.BigTables
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.Forced
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# Fi23 × CertKitBig: the final theorem with the minimal data interface

Given fast tables (`Fi23Tables`), classes `k < K` given by two valid path codes `xs k`, `ys k`
(the representative is the commutator `[x,y]`, code `commCode x y`), a number of exponents `ord`,
exact centraliser orbit lists `A k i`, and the kernel-checked facts below, `commutatorSet J = univ`.
All of `Setup` (invariance, cover, base, transversal membership, code facts) is discharged here.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The length of the list filtering `List.range N` by a decidable predicate equals the cardinality of the corresponding `Finset` filter. -/
theorem length_filter_range (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range N).filter fun q => decide (p q)).length = ((Finset.range N).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext q
  simp [List.mem_filter]

namespace Fi23Tables

variable (T : Fi23Tables)

/-- The search configuration for a pair of class representative codes. -/
@[expose] def cfg (ord : ℕ) (FXs : ℕ) (FX : List (List ℕ × List ℕ)) (cg cg2 : List PA) :
    Cfg 31671 6 (List PA) where
  E := pathEnc T.path
  lab := T.lab
  Ts := fun i _ => pathTs T.path i
  ord := ord
  cg := cg
  cg2 := cg2
  FX := FX
  FXs := FXs

/-- Every element of `Gp` fixing the points below `i` is matched, at the same image of `i`, by a path-coded transversal element from `pathTs T.path i` that also fixes the points below `i`. -/
theorem cover : ∀ i < 6, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
    ∃ τ ∈ Gp, ∃ t ∈ pathTs T.path i, (pathEnc T.path).PR t τ ∧ (∀ j < i, app τ j = j) ∧
      app τ i = app x i :=
  pathTs_cover T.path fi23_cover_raw

/-- `Setup` for a pair of valid codes (with `FX` supplied together with its specification). -/
theorem setup (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) {cg cg2 : List PA}
    (hg : T.path.Valid cg) (hg2 : T.path.Valid cg2)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧ (∀ y < 31671, (y ∈ fp.1 ↔ app (T.path.perm cg ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (T.path.perm cg2 ^ e) y = y))) :
    Setup Gp (T.path.perm cg) (T.path.perm cg2) (T.cfg ord FXs FX cg cg2) where
  hmn := by norm_num
  FX_spec := hFX
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := T.lab_inv
  Ts_mem := fun i hi _ t ht => pathTs_mem T.path hi ht
  cover := fun i hi x hx xc hxc y hy hyc hag => by
    obtain ⟨τ, hτ, t, ht, h1, h2, h3⟩ := T.cover i hi (x⁻¹ * y) (Gp.mul_mem (Gp.inv_mem hx) hy)
      (fun j hj => by rw [app_mul, hag j hj, app_inv_app])
    exact ⟨τ, hτ, t, ht, h1, h2, h3⟩
  base := fi23_base

/-- The search configuration with forced levels (`frc`: the forcing table of the first class). -/
@[expose] def cfgF (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    (cg cg2 : List PA) : Cfg 31671 6 (List PA) where
  E := pathEnc T.path
  lab := T.lab
  Ts := forcedTs T.path cg2 frc T.pos
  ord := ord
  cg := cg
  cg2 := cg2
  FX := FX
  FXs := FXs

/-- Assembles the `Setup` for a pair of valid codes `cg`, `cg2` with forced-image data and fixed-point specifications supplied. -/
theorem setupF (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    {cg cg2 : List PA} (hg : T.path.Valid cg) (hg2 : T.path.Valid cg2)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧ app (T.path.perm cg ^ e) j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧ (∀ y < 31671, (y ∈ fp.1 ↔ app (T.path.perm cg ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (T.path.perm cg2 ^ e) y = y))) :
    Setup Gp (T.path.perm cg) (T.path.perm cg2) (T.cfgF ord FXs FX frc cg cg2) where
  hmn := by norm_num
  FX_spec := hFX
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := T.lab_inv
  Ts_mem := fun i hi x t ht => forcedTs_mem T.path cg2 frc T.pos hi x ht
  cover := forced_cover T.path (by norm_num) ⟨hg, rfl⟩ ⟨hg2, rfl⟩ frc T.pos hfrc
    (fun i hi k hk => T.pos_eq i hi k hk) fi23_cover_raw
  base := fi23_base

/-- The code of a commutator of two valid codes is valid. -/
theorem valid_comm {x y : List PA} (hx : T.path.Valid x) (hy : T.path.Valid y) :
    T.path.Valid (commCode x y) := by
  intro a ha
  unfold commCode at ha
  simp only [List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · exact hx a h
  · exact hy a h
  · exact T.path.valid_inv hx a h
  · exact T.path.valid_inv hy a h

/-- The permutation coded by `commCode x y` is the commutator of the permutations coded by `x` and `y`. -/
theorem perm_comm {x y : List PA} (hx : T.path.Valid x) (hy : T.path.Valid y) :
    T.path.perm (commCode x y) =
      T.path.perm x * T.path.perm y * (T.path.perm x)⁻¹ * (T.path.perm y)⁻¹ :=
  (pathEnc T.path).pr_unique ⟨T.valid_comm hx hy, rfl⟩
    (pathEnc_comm T.path ⟨hx, rfl⟩ ⟨hy, rfl⟩)

/-- computable label count of the permutation coded by `cs` -/
def cntF (cs : List PA) (e c : ℕ) : ℕ :=
  ((List.range 31671).filter fun q => T.lab q ((fun z => T.path.ev cs z)^[e] q) = c).length

/-- The computable label count `cntF` of a valid code agrees with the abstract label count `labCount` of its permutation. -/
theorem cntF_eq {cs : List PA} (hv : T.path.Valid cs) (e c : ℕ) :
    T.cntF cs e c = labCount T.lab 31671 (T.path.perm cs) e c := by
  classical
  unfold cntF labCount
  have : ((List.range 31671).filter fun q =>
      T.lab q ((fun z => T.path.ev cs z)^[e] q) = c) =
      ((List.range 31671).filter fun q => T.lab q (app (T.path.perm cs ^ e) q) = c) := by
    apply List.filter_congr
    intro q hq
    rw [List.mem_range] at hq
    rw [iter_ev ⟨hv, rfl⟩ e q hq]
  rw [this]
  exact length_filter_range 31671 (fun q => T.lab q (app (T.path.perm cs ^ e) q) = c)

/-- certified order from the base points only -/
theorem orderOf_cert {cs : List PA} (hv : T.path.Valid cs) {o : ℕ} (ho : 0 < o)
    (h1 : ∀ j < 6, (fun z => T.path.ev cs z)^[o] j = j)
    (h2 : ∀ p ∈ Nat.primeFactorsList o, ∃ j < 6, (fun z => T.path.ev cs z)^[o / p] j ≠ j) :
    orderOf (T.path.perm cs) = o := by
  refine orderOf_eq_of_base (m := 6) fi23_base (T.path.perm_mem _ hv) ho (fun j hj => ?_)
    (fun p hp hpo => ?_)
  · rw [← iter_ev ⟨hv, rfl⟩ o j (by omega)]; exact h1 j hj
  · obtain ⟨j, hj, hne⟩ := h2 p ((Nat.mem_primeFactorsList ho.ne').2 ⟨hp, hpo⟩)
    refine ⟨j, hj, ?_⟩
    rw [← iter_ev ⟨hv, rfl⟩ (o / p) j (by omega)]; exact hne

/-- two path codes equal on the base points give the same permutation -/
theorem perm_eq_of_base {x y : List PA} (hx : T.path.Valid x) (hy : T.path.Valid y)
    (h : ∀ j < 6, T.path.ev x j = T.path.ev y j) : T.path.perm x = T.path.perm y := by
  have hxG := T.path.perm_mem x hx
  have hyG := T.path.perm_mem y hy
  have : (T.path.perm x)⁻¹ * T.path.perm y = 1 := by
    apply fi23_base _ (Gp.mul_mem (Gp.inv_mem hxG) hyG)
    intro j hj
    rw [app_mul, ← T.path.ev_eq y hy j (by omega), ← h j hj, T.path.ev_eq x hx j (by omega),
      app_inv_app]
  exact inv_mul_eq_one.1 this

end Fi23Tables

open Fi23Tables in
/-- **Fi23 end-to-end.**  `commutatorSet J = univ` from the kernel-checkable class data. -/
theorem fi23_ore_of_data (T : Fi23Tables) {K : ℕ} (xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (A : Fin K → ℕ → List ℕ)
    (hvx : ∀ k, T.path.Valid (xs k)) (hvy : ∀ k, T.path.Valid (ys k))
    (hne : ∀ k, ∃ p < 31671, T.path.ev (commCode (xs k) (ys k)) p ≠ p)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧
      (∀ y < 31671, (y ∈ fp.1 ↔ app (T.path.perm (commCode (xs j) (ys j)) ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (T.path.perm (commCode (xs k) (ys k)) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < 6, ∀ t ∈ pathTs T.path i,
      T.path.ev t i ∈ A k i ∨
      (T.cfg ord FXs (FXf k k) (commCode (xs k) (ys k)) (commCode (xs k) (ys k))).condK i [] t
        = false ∨
      (T.cfg ord FXs (FXf k k) (commCode (xs k) (ys k)) (commCode (xs k) (ys k))).sub
        (6 - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k →
      (T.cfg ord FXs (FXf j k) (commCode (xs j) (ys j)) (commCode (xs k) (ys k))).sub 6 0 [] = 0)
    (hsum : 4089470473293004800 ≤ 1 + ∑ k : Fin K, 4089470473293004800 / Nprod (A k) 0 6) :
    commutatorSet J = Set.univ := by
  refine ore_J_of_Gp ?_
  refine ore_of_big_classes (K := K) (order := 4089470473293004800) card_Gp
    (fun k => T.path.perm (commCode (xs k) (ys k)))
    (fun k => T.path.perm_mem _ (T.valid_comm (hvx k) (hvy k)))
    (fun k h => ?_) (fun k => ?_)
    (fun j k => T.cfg ord FXs (FXf j k) (commCode (xs j) (ys j)) (commCode (xs k) (ys k)))
    (fun j k => T.setup ord FXs (FXf j k) (T.valid_comm (hvx j) (hvy j))
      (T.valid_comm (hvx k) (hvy k)) (hFX j k))
    A hcls hpair hsum
  · obtain ⟨p, hp, hne'⟩ := hne k
    apply hne'
    rw [T.path.ev_eq _ (T.valid_comm (hvx k) (hvy k)) p hp, h, app_one]
  · refine ⟨T.path.perm (xs k), T.path.perm_mem _ (hvx k), T.path.perm (ys k),
      T.path.perm_mem _ (hvy k), ?_⟩
    exact T.perm_comm (hvx k) (hvy k)


open Fi23Tables in
/-- **Fi23 end-to-end with forced levels.**  `frc k` is the forcing table of class `k` (as the
first argument `g` of the search); at a forced level the candidate list is a single node. -/
theorem fi23_ore_of_data_forced (T : Fi23Tables) {K : ℕ} (xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (frc : Fin K → ℕ → Option (ℕ × ℕ))
    (A : Fin K → ℕ → List ℕ)
    (hvx : ∀ k, T.path.Valid (xs k)) (hvy : ∀ k, T.path.Valid (ys k))
    (hne : ∀ k, ∃ p < 31671, T.path.ev (commCode (xs k) (ys k)) p ≠ p)
    (hfrc : ∀ k, ∀ i < 6, ∀ e j, frc k i = some (e, j) →
      j < i ∧ app (T.path.perm (commCode (xs k) (ys k)) ^ e) j = i)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧
      (∀ y < 31671, (y ∈ fp.1 ↔ app (T.path.perm (commCode (xs j) (ys j)) ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (T.path.perm (commCode (xs k) (ys k)) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < 6, ∀ t ∈ forcedTs T.path (commCode (xs k) (ys k)) (frc k) T.pos i [],
      T.path.ev t i ∈ A k i ∨
      (T.cfgF ord FXs (FXf k k) (frc k) (commCode (xs k) (ys k)) (commCode (xs k) (ys k))).condK
        i [] t = false ∨
      (T.cfgF ord FXs (FXf k k) (frc k) (commCode (xs k) (ys k)) (commCode (xs k) (ys k))).sub
        (6 - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k →
      (T.cfgF ord FXs (FXf j k) (frc j) (commCode (xs j) (ys j)) (commCode (xs k) (ys k))).sub
        6 0 [] = 0)
    (hsum : 4089470473293004800 ≤ 1 + ∑ k : Fin K, 4089470473293004800 / Nprod (A k) 0 6) :
    commutatorSet J = Set.univ := by
  refine ore_J_of_Gp ?_
  refine ore_of_big_classes (K := K) (order := 4089470473293004800) card_Gp
    (fun k => T.path.perm (commCode (xs k) (ys k)))
    (fun k => T.path.perm_mem _ (T.valid_comm (hvx k) (hvy k)))
    (fun k h => ?_) (fun k => ?_)
    (fun j k => T.cfgF ord FXs (FXf j k) (frc j) (commCode (xs j) (ys j))
      (commCode (xs k) (ys k)))
    (fun j k => T.setupF ord FXs (FXf j k) (frc j) (T.valid_comm (hvx j) (hvy j))
      (T.valid_comm (hvx k) (hvy k)) (hfrc j) (hFX j k))
    A hcls hpair hsum
  · obtain ⟨p, hp, hne'⟩ := hne k
    apply hne'
    rw [T.path.ev_eq _ (T.valid_comm (hvx k) (hvy k)) p hp, h, app_one]
  · refine ⟨T.path.perm (xs k), T.path.perm_mem _ (hvx k), T.path.perm (ys k),
      T.path.perm_mem _ (hvy k), ?_⟩
    exact T.perm_comm (hvx k) (hvy k)

open Fi23Tables in
/-- **Fi23 end-to-end, final API.**  Class representatives are given as *sifted* path codes `cs k`
(short), with commutator witnesses `xs k`, `ys k` compared on the 6 base points only; forced
levels; pair non-conjugacy by certified orders, label counts, or the search. -/
theorem fi23_ore_v2 (T : Fi23Tables) {K : ℕ} (cs xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (frc : Fin K → ℕ → Option (ℕ × ℕ))
    (A : Fin K → ℕ → List ℕ) (ordv : Fin K → ℕ)
    (hvc : ∀ k, T.path.Valid (cs k)) (hvx : ∀ k, T.path.Valid (xs k))
    (hvy : ∀ k, T.path.Valid (ys k))
    (hbase : ∀ k, ∀ j < 6, T.path.ev (cs k) j = T.path.ev (commCode (xs k) (ys k)) j)
    (hne : ∀ k, ∃ p < 31671, T.path.ev (cs k) p ≠ p)
    (hord : ∀ k, 0 < ordv k ∧ (∀ j < 6, (fun z => T.path.ev (cs k) z)^[ordv k] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList (ordv k),
        ∃ j < 6, (fun z => T.path.ev (cs k) z)^[ordv k / p] j ≠ j)
    (hfrc : ∀ k, ∀ i < 6, ∀ e j, frc k i = some (e, j) →
      j < i ∧ app (T.path.perm (cs k) ^ e) j = i)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 31671) ∧
      (∀ y ∈ fp.2, y < 31671) ∧
      (∀ y < 31671, (y ∈ fp.1 ↔ app (T.path.perm (cs j) ^ e) y = y)) ∧
      (∀ y < 31671, (y ∈ fp.2 ↔ app (T.path.perm (cs k) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < 6, ∀ t ∈ forcedTs T.path (cs k) (frc k) T.pos i [],
      T.path.ev t i ∈ A k i ∨
      (T.cfgF ord FXs (FXf k k) (frc k) (cs k) (cs k)).condK i [] t = false ∨
      (T.cfgF ord FXs (FXf k k) (frc k) (cs k) (cs k)).sub (6 - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k → ordv j ≠ ordv k ∨
      (∃ e c, T.cntF (cs j) e c ≠ T.cntF (cs k) e c) ∨
      (T.cfgF ord FXs (FXf j k) (frc j) (cs j) (cs k)).sub 6 0 [] = 0)
    (hsum : 4089470473293004800 ≤ 1 + ∑ k : Fin K, 4089470473293004800 / Nprod (A k) 0 6) :
    commutatorSet J = Set.univ := by
  refine ore_J_of_Gp ?_
  have hcomm : ∀ k, T.path.perm (cs k) = T.path.perm (xs k) * T.path.perm (ys k) *
      (T.path.perm (xs k))⁻¹ * (T.path.perm (ys k))⁻¹ := fun k => by
    rw [T.perm_eq_of_base (hvc k) (T.valid_comm (hvx k) (hvy k)) (hbase k),
      T.perm_comm (hvx k) (hvy k)]
  have hordeq : ∀ k, orderOf (T.path.perm (cs k)) = ordv k := fun k =>
    T.orderOf_cert (hvc k) (hord k).1 (hord k).2.1 (hord k).2.2
  refine ore_of_big_classes_nc (K := K) (order := 4089470473293004800) card_Gp
    (fun k => T.path.perm (cs k)) (fun k => T.path.perm_mem _ (hvc k))
    (fun k h => ?_) (fun k => ?_)
    (fun j k => T.cfgF ord FXs (FXf j k) (frc j) (cs j) (cs k))
    (fun j k => T.setupF ord FXs (FXf j k) (frc j) (hvc j) (hvc k) (hfrc j) (hFX j k))
    A hcls (fun j k hjk => ?_) hsum
  · obtain ⟨p, hp, hne'⟩ := hne k
    apply hne'
    rw [T.path.ev_eq _ (hvc k) p hp, h, app_one]
  · exact ⟨T.path.perm (xs k), T.path.perm_mem _ (hvx k), T.path.perm (ys k),
      T.path.perm_mem _ (hvy k), hcomm k⟩
  · rcases hpair j k hjk with h | ⟨e, c, h⟩ | h
    · exact no_transporter_of_order_ne (by rw [hordeq, hordeq]; exact h) Gp
    · refine no_transporter_of_count_ne T.lab_inv e c ?_
      rw [← T.cntF_eq (hvc j), ← T.cntF_eq (hvc k)]
      exact h
    · exact no_transporter (T.setupF ord FXs (FXf j k) (frc j) (hvc j) (hvc k) (hfrc j)
        (hFX j k)) h

end CFSG.LeanEval.Ore.Fi23S
