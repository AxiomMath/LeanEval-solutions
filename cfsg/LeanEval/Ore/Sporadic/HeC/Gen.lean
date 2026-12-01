module

public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.Forced
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# He × CertKitBig: the generic end of the pipeline (any permutation group with path data)

The statement of `Fi23S.fi23_ore_v2` with the concrete tables abstracted: path data `D` for a chain of
`m` levels on `n` points, a labelling `lab` invariant under `Gp`, the forcing inverse `pos`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ} {Gp : Subgroup (P n)}

theorem length_filter_range (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range N).filter fun q => decide (p q)).length = ((Finset.range N).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext q
  simp [List.mem_filter]

/-- The search configuration with forced levels. -/
@[expose] def cfgG (D : PathData n m Gp) (lab : ℕ → ℕ → ℕ) (pos : ℕ → ℕ → ℕ) (ord FXs : ℕ)
    (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ)) (cg cg2 : List PA) :
    Cfg n m (List PA) where
  E := pathEnc D
  lab := lab
  Ts := forcedTs D cg2 frc pos
  ord := ord
  cg := cg
  cg2 := cg2
  FX := FX
  FXs := FXs

theorem setupG (D : PathData n m Gp) (lab : ℕ → ℕ → ℕ) (pos : ℕ → ℕ → ℕ) (hmn : m ≤ n)
    (lab_inv : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → lab (app σ p) (app σ q) = lab p q)
    (base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i)
    (hpos : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    {cg cg2 : List PA} (hg : D.Valid cg) (hg2 : D.Valid cg2)
    (hfrc : ∀ i < m, ∀ e j, frc i = some (e, j) → j < i ∧ app (D.perm cg ^ e) j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < n) ∧
      (∀ y ∈ fp.2, y < n) ∧ (∀ y < n, (y ∈ fp.1 ↔ app (D.perm cg ^ e) y = y)) ∧
      (∀ y < n, (y ∈ fp.2 ↔ app (D.perm cg2 ^ e) y = y))) :
    Setup Gp (D.perm cg) (D.perm cg2) (cfgG D lab pos ord FXs FX frc cg cg2) where
  hmn := hmn
  FX_spec := hFX
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := lab_inv
  Ts_mem := fun i hi x t ht => forcedTs_mem D cg2 frc pos hi x ht
  cover := forced_cover D hmn ⟨hg, rfl⟩ ⟨hg2, rfl⟩ frc pos hfrc hpos hcov
  base := base

theorem valid_comm' (D : PathData n m Gp) {x y : List PA} (hx : D.Valid x) (hy : D.Valid y) :
    D.Valid (commCode x y) := by
  intro a ha
  unfold commCode at ha
  simp only [List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · exact hx a h
  · exact hy a h
  · exact D.valid_inv hx a h
  · exact D.valid_inv hy a h

theorem perm_comm' (D : PathData n m Gp) {x y : List PA} (hx : D.Valid x) (hy : D.Valid y) :
    D.perm (commCode x y) = D.perm x * D.perm y * (D.perm x)⁻¹ * (D.perm y)⁻¹ :=
  (pathEnc D).pr_unique ⟨valid_comm' D hx hy, rfl⟩ (pathEnc_comm D ⟨hx, rfl⟩ ⟨hy, rfl⟩)

/-- computable label count of the permutation coded by `cs` -/
@[expose] def cntG (D : PathData n m Gp) (lab : ℕ → ℕ → ℕ) (cs : List PA) (e c : ℕ) : ℕ :=
  ((List.range n).filter fun q => lab q ((fun z => D.ev cs z)^[e] q) = c).length

theorem cntG_eq (D : PathData n m Gp) (lab : ℕ → ℕ → ℕ) {cs : List PA} (hv : D.Valid cs)
    (e c : ℕ) : cntG D lab cs e c = labCount lab n (D.perm cs) e c := by
  classical
  unfold cntG labCount
  have : ((List.range n).filter fun q => lab q ((fun z => D.ev cs z)^[e] q) = c) =
      ((List.range n).filter fun q => lab q (app (D.perm cs ^ e) q) = c) := by
    apply List.filter_congr
    intro q hq
    rw [List.mem_range] at hq
    rw [iter_ev ⟨hv, rfl⟩ e q hq]
  rw [this]
  exact length_filter_range n (fun q => lab q (app (D.perm cs ^ e) q) = c)

theorem orderOf_cert (D : PathData n m Gp)
    (base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1) (hmn : m ≤ n)
    {cs : List PA} (hv : D.Valid cs) {o : ℕ} (ho : 0 < o)
    (h1 : ∀ j < m, (fun z => D.ev cs z)^[o] j = j)
    (h2 : ∀ p ∈ Nat.primeFactorsList o, ∃ j < m, (fun z => D.ev cs z)^[o / p] j ≠ j) :
    orderOf (D.perm cs) = o := by
  refine orderOf_eq_of_base (m := m) base (D.perm_mem _ hv) ho (fun j hj => ?_)
    (fun p hp hpo => ?_)
  · rw [← iter_ev ⟨hv, rfl⟩ o j (by omega)]; exact h1 j hj
  · obtain ⟨j, hj, hne⟩ := h2 p ((Nat.mem_primeFactorsList ho.ne').2 ⟨hp, hpo⟩)
    refine ⟨j, hj, ?_⟩
    rw [← iter_ev ⟨hv, rfl⟩ (o / p) j (by omega)]; exact hne

theorem perm_eq_of_base' (D : PathData n m Gp)
    (base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1) (hmn : m ≤ n)
    {x y : List PA} (hx : D.Valid x) (hy : D.Valid y)
    (h : ∀ j < m, D.ev x j = D.ev y j) : D.perm x = D.perm y := by
  have hxG := D.perm_mem x hx
  have hyG := D.perm_mem y hy
  have : (D.perm x)⁻¹ * D.perm y = 1 := by
    apply base _ (Gp.mul_mem (Gp.inv_mem hxG) hyG)
    intro j hj
    rw [app_mul, ← D.ev_eq y hy j (by omega), ← h j hj, D.ev_eq x hx j (by omega),
      app_inv_app]
  exact inv_mul_eq_one.1 this

/-- **End-to-end** (sifted class representatives, forced levels, orders / label counts / search
for pairwise non-conjugacy). -/
theorem ore_v2_gen (D : PathData n m Gp) (lab : ℕ → ℕ → ℕ) (pos : ℕ → ℕ → ℕ) (hmn : m ≤ n)
    (lab_inv : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → lab (app σ p) (app σ q) = lab p q)
    (base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1)
    (hcov : ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.τ i k) j = j) ∧ app (D.τ i k) i = app x i)
    (hpos : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    {order : ℕ} (hcard : Nat.card Gp = order)
    {K : ℕ} (cs xs ys : Fin K → List PA) (ord FXs : ℕ)
    (FXf : Fin K → Fin K → List (List ℕ × List ℕ)) (frc : Fin K → ℕ → Option (ℕ × ℕ))
    (A : Fin K → ℕ → List ℕ) (ordv : Fin K → ℕ)
    (hvc : ∀ k, D.Valid (cs k)) (hvx : ∀ k, D.Valid (xs k)) (hvy : ∀ k, D.Valid (ys k))
    (hbase : ∀ k, ∀ j < m, D.ev (cs k) j = D.ev (commCode (xs k) (ys k)) j)
    (hne : ∀ k, ∃ p < n, D.ev (cs k) p ≠ p)
    (hord : ∀ k, 0 < ordv k ∧ (∀ j < m, (fun z => D.ev (cs k) z)^[ordv k] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList (ordv k),
        ∃ j < m, (fun z => D.ev (cs k) z)^[ordv k / p] j ≠ j)
    (hfrc : ∀ k, ∀ i < m, ∀ e j, frc k i = some (e, j) →
      j < i ∧ app (D.perm (cs k) ^ e) j = i)
    (hFX : ∀ j k, ∀ fp ∈ FXf j k, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < n) ∧
      (∀ y ∈ fp.2, y < n) ∧
      (∀ y < n, (y ∈ fp.1 ↔ app (D.perm (cs j) ^ e) y = y)) ∧
      (∀ y < n, (y ∈ fp.2 ↔ app (D.perm (cs k) ^ e) y = y)))
    (hcls : ∀ k, ∀ i < m, ∀ t ∈ forcedTs D (cs k) (frc k) pos i [],
      D.ev t i ∈ A k i ∨
      (cfgG D lab pos ord FXs (FXf k k) (frc k) (cs k) (cs k)).condK i [] t = false ∨
      (cfgG D lab pos ord FXs (FXf k k) (frc k) (cs k) (cs k)).sub (m - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k : Fin K, j < k → ordv j ≠ ordv k ∨
      (∃ e c, cntG D lab (cs j) e c ≠ cntG D lab (cs k) e c) ∨
      (cfgG D lab pos ord FXs (FXf j k) (frc j) (cs j) (cs k)).sub m 0 [] = 0)
    (hsum : order ≤ 1 + ∑ k : Fin K, order / Nprod (A k) 0 m) :
    commutatorSet Gp = Set.univ := by
  have hcomm : ∀ k, D.perm (cs k) = D.perm (xs k) * D.perm (ys k) *
      (D.perm (xs k))⁻¹ * (D.perm (ys k))⁻¹ := fun k => by
    rw [perm_eq_of_base' D base hmn (hvc k) (valid_comm' D (hvx k) (hvy k)) (hbase k),
      perm_comm' D (hvx k) (hvy k)]
  have hordeq : ∀ k, orderOf (D.perm (cs k)) = ordv k := fun k =>
    orderOf_cert D base hmn (hvc k) (hord k).1 (hord k).2.1 (hord k).2.2
  have setup : ∀ j k, Setup Gp (D.perm (cs j)) (D.perm (cs k))
      (cfgG D lab pos ord FXs (FXf j k) (frc j) (cs j) (cs k)) := fun j k =>
    setupG D lab pos hmn lab_inv base hcov hpos ord FXs (FXf j k) (frc j) (hvc j) (hvc k)
      (hfrc j) (hFX j k)
  refine ore_of_big_classes_nc (K := K) (order := order) hcard
    (fun k => D.perm (cs k)) (fun k => D.perm_mem _ (hvc k))
    (fun k h => ?_) (fun k => ?_)
    (fun j k => cfgG D lab pos ord FXs (FXf j k) (frc j) (cs j) (cs k))
    setup A hcls (fun j k hjk => ?_) hsum
  · obtain ⟨p, hp, hne'⟩ := hne k
    apply hne'
    rw [D.ev_eq _ (hvc k) p hp, h, app_one]
  · exact ⟨D.perm (xs k), D.perm_mem _ (hvx k), D.perm (ys k),
      D.perm_mem _ (hvy k), hcomm k⟩
  · rcases hpair j k hjk with h | ⟨e, c, h⟩ | h
    · exact no_transporter_of_order_ne (by rw [hordeq, hordeq]; exact h) Gp
    · refine no_transporter_of_count_ne lab_inv e c ?_
      rw [← cntG_eq D lab (hvc j), ← cntG_eq D lab (hvc k)]
      exact h
    · exact no_transporter (setup j k) h

end CFSG.LeanEval.Ore.HeC
