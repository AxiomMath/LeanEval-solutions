module

public import LeanEval.Ore.Sporadic.CertKitBig.Decomp
public import LeanEval.Ore.Sporadic.CertKitBig.Path

/-!
# CertKitBig: Schreier trees over letter tables → `PathData` and `TransvData`

Generic in the group: letters `l < nl` are permutations `σ_l ∈ Gp` given by pointwise tables `Lt l`
and inverse tables `Li l`.  A tree at level `i` is given by parents `par i k < k` and letters
`lab i k < nl` (`k < cnt i`), and denotes `τ_{i,0} = 1`, `τ_{i,k} = σ_{lab i k} τ_{i,par i k}`.
Only pointwise (kernel-checkable) facts are needed: `τ_{i,k}` fixes the base points `< i`, and the
images `τ_{i,k}(i)` are pairwise distinct (checked through an inverse table `pos`).
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ}

/-- The pointwise tables and trees. -/
structure TreeData (n m : ℕ) where
  nl : ℕ
  Lt : ℕ → ℕ → ℕ
  Li : ℕ → ℕ → ℕ
  cnt : ℕ → ℕ
  par : ℕ → ℕ → ℕ
  lab : ℕ → ℕ → ℕ

namespace TreeData

variable (D : TreeData n m)

/-- pointwise `τ_{i,k}` (fuel) -/
@[expose] def tevF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x => if k = 0 then x else D.Lt (D.lab i k) (tevF i f (D.par i k) x)

/-- pointwise `τ_{i,k}⁻¹` (fuel) -/
@[expose] def tinvF (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, k, x => if k = 0 then x else tinvF i f (D.par i k) (D.Li (D.lab i k) x)

/-- Pointwise `τ_{i,k}` (evaluator with fuel `k`). -/
@[expose] def tev (i k x : ℕ) : ℕ := D.tevF i k k x
/-- Pointwise `τ_{i,k}⁻¹` (evaluator with fuel `k`). -/
@[expose] def tinv (i k x : ℕ) : ℕ := D.tinvF i k k x

end TreeData

variable {Gp : Subgroup (P n)}

/-- Facts about the letters and trees (all pointwise / finite). -/
structure TreeFacts (Gp : Subgroup (P n)) (m : ℕ) (D : TreeData n m) : Prop where
  letters : ∀ l < D.nl, ∃ σ ∈ Gp, (∀ p < n, D.Lt l p = app σ p) ∧ (∀ p < n, D.Li l p = app σ⁻¹ p)
  shape : ∀ i < m, ∀ k < D.cnt i, 0 < k → D.par i k < k ∧ D.lab i k < D.nl

open Classical in
/-- a chosen permutation for each letter -/
@[expose] noncomputable def TreeData.sig (D : TreeData n m) (Gp : Subgroup (P n)) (l : ℕ) : P n :=
  if h : ∃ σ ∈ Gp, (∀ p < n, D.Lt l p = app σ p) ∧ (∀ p < n, D.Li l p = app σ⁻¹ p)
  then h.choose else 1

/-- the permutation of the tree node -/
@[expose] noncomputable def TreeData.tauF (D : TreeData n m) (Gp : Subgroup (P n)) (i : ℕ) :
    ℕ → ℕ → P n
  | 0, _ => 1
  | f + 1, k => if k = 0 then 1 else D.sig Gp (D.lab i k) * tauF D Gp i f (D.par i k)

/-- The permutation `τ_{i,k}` denoted by the Schreier tree at level `i`. -/
@[expose] noncomputable def TreeData.tau (D : TreeData n m) (Gp : Subgroup (P n)) (i k : ℕ) : P n :=
  D.tauF Gp i k k

/-- The letter tables of a letter `l < nl` are the permutation `σ_l ∈ Gp` and its inverse. -/
theorem TreeData.sig_spec (D : TreeData n m) (F : TreeFacts Gp m D) {l : ℕ} (hl : l < D.nl) :
    D.sig Gp l ∈ Gp ∧ (∀ p < n, D.Lt l p = app (D.sig Gp l) p) ∧
      (∀ p < n, D.Li l p = app (D.sig Gp l)⁻¹ p) := by
  have h := F.letters l hl
  unfold TreeData.sig
  rw [dif_pos h]
  exact h.choose_spec

/-- The tree permutations `τ_{i,k}` lie in `Gp` and their pointwise evaluators agree with them and their inverses. -/
theorem TreeData.tauF_mem (D : TreeData n m) (F : TreeFacts Gp m D) {i : ℕ} (hi : i < m) :
    ∀ f k : ℕ, k < D.cnt i → k ≤ f → D.tauF Gp i f k ∈ Gp ∧
      (∀ p < n, D.tevF i f k p = app (D.tauF Gp i f k) p) ∧
      (∀ p < n, D.tinvF i f k p = app (D.tauF Gp i f k)⁻¹ p) := by
  intro f
  induction f with
  | zero =>
    intro k hk hkf
    obtain rfl : k = 0 := by omega
    refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · simp [TreeData.tauF]
    · simp [TreeData.tevF, TreeData.tauF, app_one]
    · simp [TreeData.tinvF, TreeData.tauF, app_one]
  | succ f ih =>
    intro k hk hkf
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
      · simp [TreeData.tauF]
      · simp [TreeData.tevF, TreeData.tauF, app_one]
      · simp [TreeData.tinvF, TreeData.tauF, app_one]
    · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨hp, hl⟩ := F.shape i hi k hk hk0'
      have hpk : D.par i k < D.cnt i := by omega
      obtain ⟨h1, h2, h3⟩ := ih (D.par i k) hpk (by omega)
      obtain ⟨s1, s2, s3⟩ := D.sig_spec F hl
      have e : D.tauF Gp i (f + 1) k = D.sig Gp (D.lab i k) * D.tauF Gp i f (D.par i k) := by
        simp [TreeData.tauF, hk0]
      refine ⟨?_, fun p hp' => ?_, fun p hp' => ?_⟩
      · rw [e]; exact Gp.mul_mem s1 h1
      · simp only [TreeData.tevF, hk0, if_false]
        rw [e, app_mul, ← h2 p hp', s2 _ ?_]
        rw [h2 p hp']; exact app_lt _ hp'
      · simp only [TreeData.tinvF, hk0, if_false]
        rw [e, mul_inv_rev, app_mul]
        have hlt : D.Li (D.lab i k) p < n := by rw [s3 p hp']; exact app_lt _ hp'
        rw [h3 _ hlt, s3 p hp']

/-- The path data of a tree family. -/
@[expose] noncomputable def pathDataOfTrees (D : TreeData n m) (F : TreeFacts Gp m D) : PathData n m Gp where
  cnt := D.cnt
  τ := D.tau Gp
  tev := D.tev
  tinv := D.tinv
  τ_mem := fun i hi k hk => (D.tauF_mem F hi k k hk le_rfl).1
  tev_eq := fun i hi k hk p hp => (D.tauF_mem F hi k k hk le_rfl).2.1 p hp
  tinv_eq := fun i hi k hk p hp => (D.tauF_mem F hi k k hk le_rfl).2.2 p hp

/-- Transversal conditions from pointwise checks: `τ_{i,k}` fixes the base points `< i`, and
the images `τ_{i,k}(i)` are pairwise distinct (witnessed by an inverse table `pos`). -/
theorem transvData_of_trees (D : TreeData n m) (F : TreeFacts Gp m D) (hmn : m ≤ n)
    (fixC : ∀ i < m, ∀ k < D.cnt i, ∀ j < i, D.tev i k j = j)
    (pos : ℕ → ℕ → ℕ) (posC : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k) :
    TransvData Gp m D.cnt (D.tau Gp) where
  mem := fun i hi k hk => (D.tauF_mem F hi k k hk le_rfl).1
  fix := fun i hi k hk j hj => by
    have := (D.tauF_mem F hi k k hk le_rfl).2.1 j (by omega)
    rw [TreeData.tau, ← this]
    exact fixC i hi k hk j hj
  inj := fun i hi k hk k' hk' h => by
    have e1 := (D.tauF_mem F hi k k hk le_rfl).2.1 i (by omega)
    have e2 := (D.tauF_mem F hi k' k' hk' le_rfl).2.1 i (by omega)
    have h' : D.tev i k i = D.tev i k' i := by
      have := h
      simp only [TreeData.tau] at this
      rw [← e1, ← e2] at this
      exact this
    rw [← posC i hi k hk, ← posC i hi k' hk', h']

/-- **Chain facts for a tree family** (the inputs of `Setup.cover` / `Setup.base`, and the order). -/
theorem trees_chain (D : TreeData n m) (F : TreeFacts Gp m D) (hmn : m ≤ n)
    (fixC : ∀ i < m, ∀ k < D.cnt i, ∀ j < i, D.tev i k j = j)
    (pos : ℕ → ℕ → ℕ) (posC : ∀ i < m, ∀ k < D.cnt i, pos i (D.tev i k i) = k)
    (hle : Nat.card Gp ≤ prodC D.cnt 0 m) :
    (∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < D.cnt i, (∀ j < i, app (D.tau Gp i k) j = j) ∧ app (D.tau Gp i k) i = app x i) ∧
    (∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1) ∧ Nat.card Gp = prodC D.cnt 0 m :=
  have T := transvData_of_trees D F hmn fixC pos posC
  ⟨cover_of_decomp T hmn hle, base_of_decomp T hmn hle, card_of_decomp T hmn hle⟩

end CFSG.LeanEval.Ore.CertKitBig
