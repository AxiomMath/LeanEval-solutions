module

public import LeanEval.Ore.Sporadic.J4C.Cls1

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

@[expose] def iterT (T e p : Nat) : Nat := (ap11 T)^[e] p

theorem iterT_app {σ : Perm (Fin 1980)} {T : Nat} (hT : ∀ p < 1980, ap11 T p = app σ p) :
    ∀ (m p : Nat), p < 1980 → iterT T m p = app (σ ^ m) p := by
  intro m
  induction m with
  | zero => intro p _; simp [iterT, app_one]
  | succ m ih =>
    intro p hp
    unfold iterT at *
    rw [Function.iterate_succ_apply, hT p hp, ih _ (app_lt _ hp), pow_succ, app_mul]

theorem order_of_cert {σ : Perm (Fin 1980)} (hσ : σ ∈ Gp) {T o : Nat}
    (hT : ∀ p < 1980, ap11 T p = app σ p) (ho : 0 < o) (h1 : ∀ j < 3, iterT T o j = j)
    (h2 : ∀ m < o, 0 < m → ∃ j < 3, iterT T m j ≠ j) : orderOf σ = o := by
  rw [orderOf_eq_iff ho]
  refine ⟨?_, fun m hm hm0 hone => ?_⟩
  · refine chainJ.2 _ (Gp.pow_mem hσ o) (fun j hj => ?_)
    rw [← iterT_app hT o j (by omega)]
    exact h1 j hj
  · obtain ⟨j, hj, hne⟩ := h2 m hm hm0
    apply hne
    rw [iterT_app hT m j (by omega), hone, app_one]

@[expose] def clsC (kk : Nat) : Nat × Nat × Nat := CSL.getD kk (0, 0, 0)
@[expose] def clsT (kk : Nat) : Nat := TTL.getD kk 0
@[expose] def clsO (kk : Nat) : Nat := ORDL.getD kk 0
@[expose] noncomputable def tauC (kk : Nat) : Perm (Fin 1980) := nfPerm (clsC kk)

/-- table agreement, order, non-triviality of the representative of class `kk` -/
@[expose] def baseChk (kk : Nat) : Bool :=
  decide (NV (clsC kk)) &&
  (List.range 1980).all (fun p => ap11 (clsT kk) p == nfEv (clsC kk) p) &&
  decide (1 < clsO kk) &&
  (List.range 3).all (fun j => iterT (clsT kk) (clsO kk) j == j) &&
  (List.range (clsO kk)).all (fun m => m == 0 || (List.range 3).any (fun j => iterT (clsT kk) m j != j))

theorem tauC_mem {kk : Nat} (h : baseChk kk = true) : tauC kk ∈ Gp := by
  simp only [baseChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact nfPerm_mem h.1.1.1.1

theorem clsT_app {kk : Nat} (h : baseChk kk = true) : ∀ p < 1980, ap11 (clsT kk) p = app (tauC kk) p := by
  simp only [baseChk, Bool.and_eq_true, decide_eq_true_eq] at h
  intro p hp
  have := h.1.1.1.2
  rw [List.all_eq_true] at this
  have h2 := this p (List.mem_range.2 hp)
  simp only [beq_iff_eq] at h2
  rw [h2]
  exact (app_nfPerm h.1.1.1.1 hp).symm

theorem tauC_order {kk : Nat} (h : baseChk kk = true) : orderOf (tauC kk) = clsO kk := by
  have hT := clsT_app h
  have hmem := tauC_mem h
  simp only [baseChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, ho⟩, h1⟩, h2⟩ := h
  refine order_of_cert hmem hT (by omega) (fun j hj => ?_) (fun m hm hm0 => ?_)
  · rw [List.all_eq_true] at h1
    simpa using h1 j (List.mem_range.2 hj)
  · rw [List.all_eq_true] at h2
    have := h2 m (List.mem_range.2 hm)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    rcases this with h0 | ⟨j, hj, hne⟩
    · omega
    · exact ⟨j, List.mem_range.1 hj, hne⟩

theorem tauC_ne {kk : Nat} (h : baseChk kk = true) : tauC kk ≠ 1 := by
  intro h1
  have := tauC_order h
  rw [h1, orderOf_one] at this
  simp only [baseChk, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end CFSG.LeanEval.Ore.J4C
