module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Step
public import LeanEval.Ore.Sporadic.M3B.OrderA.SS

/-!
# M-3B P9: the sifting check of the Schreier–Sims bound

A level is described, on the packed side, by its size `n` and an accessor `tm k` for the packed
matrix of the `k`-th transversal element, and on the group side by `Tg k`.  `sweep` checks, for
consecutive `k`, the identity `x * T_i[k] = T_i[k'] * (T_{i+1}[k₁] * (T_{i+2}[k₂] * ⋯))` with hint
indices read from the packed numeral `H` (20 bits per index).
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

/-- packed side of a level -/
structure PLevel where
  n : ℕ
  tm : ℕ → ℕ

/-- group side of a level -/
structure GLevel (Γ : Type*) where
  n : ℕ
  Tg : ℕ → Γ

variable (D p d idP : ℕ)

/-- packed value of `T_a[k₁] * (T_{a+1}[k₂] * ⋯)` (`r` factors) -/
@[expose] def chainRes (P : ℕ → PLevel) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => idP
  | 1, H => (P a).tm (H % 2 ^ 20)
  | r + 2, H => mmA D p d ((P a).tm (H % 2 ^ 20)) d (chainRes P (a + 1) (r + 1) (H / 2 ^ 20))

@[expose] def chainOK (P : ℕ → PLevel) (a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | r + 1, H => decide (H % 2 ^ 20 < (P a).n) && chainOK P (a + 1) r (H / 2 ^ 20)

/-- the check for `c` consecutive transversal indices `k, k+1, …` of level `a` -/
@[expose] def sweep (P : ℕ → PLevel) (a r xm : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, k, H =>
    decide (k < (P a).n) && decide (H % 2 ^ 20 < (P a).n) && chainOK P (a + 1) r (H / 2 ^ 20) &&
    (mmA D p d xm d ((P a).tm k) ==
      mmA D p d ((P a).tm (H % 2 ^ 20)) d (chainRes D p d idP P (a + 1) r (H / 2 ^ 20))) &&
    sweep P a r xm c (k + 1) (H / 2 ^ (20 * (r + 1)))

/-- consecutive chunks covering `k₀ … (P a).n - 1` -/
@[expose] def sweepChunks (P : ℕ → PLevel) (a r xm : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], k => k == (P a).n
  | (c, H) :: rest, k => sweep D p d idP P a r xm c k H && sweepChunks P a r xm rest (k + c)

variable {Γ : Type*} [Group Γ]

/-- group value of `T_a[k₁] * (T_{a+1}[k₂] * ⋯ * 1)` -/
@[expose] def prodG (G : ℕ → GLevel Γ) (a : ℕ) : ℕ → ℕ → Γ
  | 0, _ => 1
  | r + 1, H => (G a).Tg (H % 2 ^ 20) * prodG G (a + 1) r (H / 2 ^ 20)

/-- the transversal list of level `a` -/
@[expose] def Tlist (G : ℕ → GLevel Γ) (a : ℕ) : List Γ := (List.range (G a).n).map (G a).Tg

theorem prodG_mem (G : ℕ → GLevel Γ) (P : ℕ → PLevel) (hn : ∀ a, (G a).n = (P a).n) :
    ∀ (r a H : ℕ), chainOK P a r H = true →
      prodG G a r H ∈ CFSG.LeanEval.Ore.M3B.SS.siftN (Tlist G) a r
  | 0, a, H, _ => by simp [prodG, CFSG.LeanEval.Ore.M3B.SS.siftN]
  | r + 1, a, H, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(G a).Tg (H % 2 ^ 20), ?_, prodG G (a + 1) r (H / 2 ^ 20),
      prodG_mem G P hn r (a + 1) _ h.2, rfl⟩
    simp only [Tlist, List.mem_map, List.mem_range]
    exact ⟨_, by rw [hn]; exact h.1, rfl⟩


section Spec

variable {D p d : ℕ} [NeZero p]

theorem cM_inj (hp : p ≤ D) (hD0 : 0 < D) {A B : Matrix (Fin d) (Fin d) (ZMod p)}
    (h : cM D A = cM D B) : A = B := by
  have hlt : ∀ x ∈ List.ofFn (fun k : Fin d => cV D (fun i => A i k)), x < D ^ d := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt D hp hD0 _
  have hlt' : ∀ x ∈ List.ofFn (fun k : Fin d => cV D (fun i => B i k)), x < D ^ d := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact cV_lt D hp hD0 _
  ext i k
  have h1 : ∀ M : Matrix (Fin d) (Fin d) (ZMod p), digit (D ^ d) (cM D M) k = cV D (fun i => M i k) := by
    intro M
    unfold cM
    rw [digit_codeL _ _ k (fun x hx => by
      obtain ⟨k', rfl⟩ := List.mem_ofFn.1 hx
      exact cV_lt D hp hD0 _) (by simp)]
    simp
  have hc : cV D (fun i => A i k) = cV D (fun i => B i k) := by
    rw [← h1 A, ← h1 B, h]
  exact congrFun (cV_inj hp hD0 hc) i

theorem chainRes_spec (hp : p ≤ D) (hD : d * (p * p) < D)
    (hidP : idP = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p)))
    (G : ℕ → GLevel (GL (Fin d) (ZMod p))) (P : ℕ → PLevel)
    (hrel : ∀ a, ∀ k < (P a).n, (P a).tm k =
      cM D ((((G a).Tg k : GL (Fin d) (ZMod p))) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hn : ∀ a, (G a).n = (P a).n) :
    ∀ (r a H : ℕ), chainOK P a r H = true →
      chainRes D p d idP P a r H =
        cM D (((prodG G a r H : GL (Fin d) (ZMod p))) : Matrix (Fin d) (Fin d) (ZMod p))
  | 0, a, H, _ => by simp [chainRes, prodG, hidP]
  | 1, a, H, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [chainRes, prodG, mul_one]
    exact hrel a _ h.1
  | r + 2, a, H, h => by
    have h' : (decide (H % 2 ^ 20 < (P a).n) && chainOK P (a + 1) (r + 1) (H / 2 ^ 20)) = true := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h'
    have ih := chainRes_spec hp hD hidP G P hrel hn (r + 1) (a + 1) (H / 2 ^ 20) h'.2
    rw [chainRes, prodG, ih, hrel a _ h'.1, mmA_spec D hp hD, Units.val_mul]

theorem sweep_spec (hp : p ≤ D) (hD : d * (p * p) < D)
    (hidP : idP = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p)))
    (G : ℕ → GLevel (GL (Fin d) (ZMod p))) (P : ℕ → PLevel)
    (hrel : ∀ a, ∀ k < (P a).n, (P a).tm k =
      cM D ((((G a).Tg k : GL (Fin d) (ZMod p))) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hn : ∀ a, (G a).n = (P a).n) (a r : ℕ) (x : GL (Fin d) (ZMod p)) :
    ∀ (c k H : ℕ), sweep D p d idP P a r (cM D (x : Matrix (Fin d) (Fin d) (ZMod p))) c k H = true →
      ∀ j < c, ∃ H' : ℕ, k + j < (G a).n ∧ H' % 2 ^ 20 < (G a).n ∧
        chainOK P (a + 1) r (H' / 2 ^ 20) = true ∧
        x * (G a).Tg (k + j) = (G a).Tg (H' % 2 ^ 20) * prodG G (a + 1) r (H' / 2 ^ 20)
  | 0, k, H, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, k, H, h, j, hj => by
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · refine ⟨H, by rw [hn]; simpa using h1, by rw [hn]; exact h2, h3, ?_⟩
      have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
      rw [hrel a _ h1, hrel a _ h2, chainRes_spec idP hp hD hidP G P hrel hn r (a + 1) _ h3,
        mmA_spec D hp hD, mmA_spec D hp hD] at h4
      have := cM_inj hp hD0 h4
      apply Units.ext
      simpa [Units.val_mul] using this
    · obtain ⟨H', e1, e2, e3, e4⟩ := sweep_spec hp hD hidP G P hrel hn a r x c (k + 1) _ h5 (j - 1)
        (by omega)
      refine ⟨H', ?_, e2, e3, ?_⟩
      · have : k + 1 + (j - 1) = k + j := by omega
        rwa [this] at e1
      · have : k + 1 + (j - 1) = k + j := by omega
        rwa [this] at e4

theorem sweepChunks_spec (hp : p ≤ D) (hD : d * (p * p) < D)
    (hidP : idP = cM D (1 : Matrix (Fin d) (Fin d) (ZMod p)))
    (G : ℕ → GLevel (GL (Fin d) (ZMod p))) (P : ℕ → PLevel)
    (hrel : ∀ a, ∀ k < (P a).n, (P a).tm k =
      cM D ((((G a).Tg k : GL (Fin d) (ZMod p))) : Matrix (Fin d) (Fin d) (ZMod p)))
    (hn : ∀ a, (G a).n = (P a).n) (a r : ℕ) (x : GL (Fin d) (ZMod p)) :
    ∀ (chunks : List (ℕ × ℕ)) (k₀ : ℕ),
      sweepChunks D p d idP P a r (cM D (x : Matrix (Fin d) (Fin d) (ZMod p))) chunks k₀ = true →
      ∀ k, k₀ ≤ k → k < (G a).n → ∃ H' : ℕ, H' % 2 ^ 20 < (G a).n ∧
        chainOK P (a + 1) r (H' / 2 ^ 20) = true ∧
        x * (G a).Tg k = (G a).Tg (H' % 2 ^ 20) * prodG G (a + 1) r (H' / 2 ^ 20)
  | [], k₀, h, k, hk0, hk => by
    simp only [sweepChunks, beq_iff_eq] at h
    have := hn a
    omega
  | (c, H) :: rest, k₀, h, k, hk0, hk => by
    simp only [sweepChunks, Bool.and_eq_true] at h
    by_cases hkc : k < k₀ + c
    · obtain ⟨H', _, e2, e3, e4⟩ := sweep_spec idP hp hD hidP G P hrel hn a r x c k₀ H h.1 (k - k₀)
        (by omega)
      have : k₀ + (k - k₀) = k := by omega
      rw [this] at e4
      exact ⟨H', e2, e3, e4⟩
    · exact sweepChunks_spec hp hD hidP G P hrel hn a r x rest (k₀ + c) h.2 k (by omega) hk

end Spec

end CFSG.LeanEval.Ore.M3B
