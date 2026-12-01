module

public import LeanEval.Ore.Sporadic.Fi23.BigLabE

/-!
# Fi23 × CertKitBig: swappable table layer

The hot loop must not use the corpus tables (`PARJ`, `LABJ`, `LL`, `tb`: ~0.2–1 ms/lookup).  A
`Fi23Tables` bundles *any* pointwise evaluators together with proofs that they agree with the
corpus ones on the relevant ranges; everything downstream (path data, labelling, its invariance,
cover and base facts) is derived from the bundle.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Fast evaluators + agreement with the corpus ones. -/
structure Fi23Tables where
  tev : ℕ → ℕ → ℕ → ℕ
  tinv : ℕ → ℕ → ℕ → ℕ
  pos0 : ℕ → ℕ
  dEv : ℕ → ℕ
  /-- inverse of `k ↦ τ_{i,k}(i)` (for forced levels) -/
  pos : ℕ → ℕ → ℕ
  h_tev : ∀ i < 6, ∀ k < CNT i, ∀ p < 31671, tev i k p = Fi23S.tev i k p
  h_tinv : ∀ i < 6, ∀ k < CNT i, ∀ p < 31671, tinv i k p = Fi23S.tinv i k p
  h_pos0 : ∀ p < 31671, pos0 p = r32 (POSJ 0) p
  h_dEv : ∀ r < 31671, dEv r = Fi23S.dEv r
  h_pos : ∀ i < 6, ∀ k < CNT i, pos i (Fi23S.tev i k i) = k

namespace Fi23Tables

variable (T : Fi23Tables)

/-- the corpus tables themselves -/
@[expose] def corpus : Fi23Tables where
  tev := Fi23S.tev
  tinv := Fi23S.tinv
  pos0 := fun p => r32 (POSJ 0) p
  dEv := Fi23S.dEv
  pos := fun i q => r32 (POSJ i) q
  h_tev := fun _ _ _ _ _ _ => rfl
  h_tinv := fun _ _ _ _ _ _ => rfl
  h_pos0 := fun _ _ => rfl
  h_dEv := fun _ _ => rfl
  h_pos := fun i hi k hk => by
    have hs := tree_shape (i := i) hi
    have h1 := tevF_eq hi k k hk le_rfl i (by omega)
    have h2 := tauP_base hi hk
    have e : Fi23S.tev i k i = r32 (PTSJ i) k := by
      unfold Fi23S.tev
      rw [h1]
      simpa [app, show i < 31671 by omega] using h2
    show r32 (POSJ i) (Fi23S.tev i k i) = k
    rw [e]; exact (hs.2.2 k hk).2

/-- path data with the fast evaluators -/
@[expose] def path : PathData 31671 6 Gp where
  cnt := CNT
  τ := tauP
  tev := T.tev
  tinv := T.tinv
  τ_mem := fun i hi k hk => tauP_mem hi hk
  tev_eq := fun i hi k hk p hp => by
    rw [T.h_tev i hi k hk p hp]; exact tevF_eq hi k k hk le_rfl p hp
  tinv_eq := fun i hi k hk p hp => by
    rw [T.h_tinv i hi k hk p hp]; exact tinvF_eq hi k k hk le_rfl p hp

theorem pos_eq (i : ℕ) (hi : i < 6) (k : ℕ) (hk : k < CNT i) : T.pos i (T.tev i k i) = k := by
  rw [T.h_tev i hi k hk i (by omega)]; exact T.h_pos i hi k hk

/-- the computable label with fast evaluators -/
@[expose] def lab (p q : ℕ) : ℕ :=
  (if T.tinv 0 (T.pos0 p) q = 0 then 1 else 0) +
    (if T.dEv (T.tinv 0 (T.pos0 p) q) = T.tinv 0 (T.pos0 p) q then 1 else 0)

theorem lab_eq {p q : ℕ} (hp : p < 31671) (hq : q < 31671) : T.lab p q = labS p q := by
  rw [← labC_eq hp hq]
  unfold lab labC
  have hpos := T.h_pos0 p hp
  have hk : r32 (POSJ 0) p < CNT 0 := by
    obtain ⟨k, hk, hkp⟩ := PTS_surj p hp
    have hs := tree_shape (i := 0) (by norm_num)
    rw [← hkp, (hs.2.2 k hk).2]; exact hk
  rw [hpos, T.h_tinv 0 (by norm_num) _ hk q hq]
  have hlt : Fi23S.tinv 0 (r32 (POSJ 0) p) q < 31671 := by
    have := tinvF_eq (i := 0) (by norm_num) (r32 (POSJ 0) p) (r32 (POSJ 0) p) hk le_rfl q hq
    unfold Fi23S.tinv; rw [this]; exact app_lt _ hq
  rw [T.h_dEv _ hlt]

theorem lab_inv : ∀ σ ∈ Gp, ∀ p q : ℕ, p < 31671 → q < 31671 →
    T.lab (app σ p) (app σ q) = T.lab p q := by
  intro σ hσ p q hp hq
  rw [T.lab_eq (app_lt σ hp) (app_lt σ hq), T.lab_eq hp hq]
  exact labS_inv σ hσ p q hp hq

end Fi23Tables

end CFSG.LeanEval.Ore.Fi23S
