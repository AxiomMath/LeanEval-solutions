module

public import LeanEval.Ore.Sporadic.HeC.Chain

/-!
# He: the orbital labelling

`labH p q = lab0 (τ_{0,p}⁻¹ q)` where `lab0` is the orbit number under the stabiliser of the point `0`;
it is invariant under `Gp`.
-/

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def labH (p q : ℕ) : ℕ := lab0H (HD.tinv 0 (posH 0 p) q)

/-- `lab0` is invariant under `x` -/
@[expose] def Inv0 (x : P 2058) : Prop := ∀ r < 2058, lab0H (app x r) = lab0H r

theorem Inv0_one : Inv0 1 := fun r _ => by simp [app_one]

theorem Inv0_mul {x y : P 2058} (hx : Inv0 x) (hy : Inv0 y) : Inv0 (x * y) := fun r hr => by
  rw [app_mul, hx _ (app_lt y hr), hy r hr]

theorem Inv0_inv {x : P 2058} (hx : Inv0 x) : Inv0 x⁻¹ := fun r hr => by
  have := hx (app x⁻¹ r) (app_lt _ hr)
  rw [app_app_inv] at this
  exact this.symm

theorem Inv0_sig {l : ℕ} (hl : l ∈ USED1) : Inv0 (HD.sig Gp l) := by
  have hlt : l < NL := by
    have : USED1 = [2, 3, 4, 5, 6, 7] := rfl
    rw [this] at hl
    have : NL = 8 := rfl
    simp at hl; omega
  have hsp := HD.sig_spec HD_facts hlt
  intro r hr
  have := lab0OK_true
  unfold lab0OK at this
  rw [List.all_eq_true] at this
  have h2 := this l hl
  rw [List.all_eq_true] at h2
  have h3 := h2 r (List.mem_range.2 hr)
  simp only [beq_iff_eq] at h3
  rw [← hsp.2.1 r hr]; exact h3

theorem used_of_lab {i : ℕ} (hi0 : i ≠ 0) (hi : i < 5) {k : ℕ} (hk : k < HD.cnt i) (hk0 : k ≠ 0) :
    HD.lab i k ∈ USED1 := by
  have := usedOK_true
  unfold usedOK at this
  rw [List.all_eq_true] at this
  have h2 := this i (List.mem_range.2 hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h | h
  · exact absurd h hi0
  · rw [List.all_eq_true] at h
    have h3 := h k (List.mem_range.2 hk)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h3
    rcases h3 with h | h
    · exact absurd h hk0
    · exact h

theorem tau_inv0 {i : ℕ} (hi0 : i ≠ 0) (hi : i < 5) :
    ∀ f k, k < HD.cnt i → k ≤ f → Inv0 (HD.tauF Gp i f k) := by
  intro f
  induction f with
  | zero => intro k _ _; simpa [TreeData.tauF] using Inv0_one
  | succ f ih =>
    intro k hk hkf
    by_cases hk0 : k = 0
    · subst hk0; simpa [TreeData.tauF] using Inv0_one
    · have hshape := HD_facts.shape i hi k hk (Nat.pos_of_ne_zero hk0)
      have e : HD.tauF Gp i (f + 1) k = HD.sig Gp (HD.lab i k) * HD.tauF Gp i f (HD.par i k) := by
        simp [TreeData.tauF, hk0]
      rw [e]
      exact Inv0_mul (Inv0_sig (used_of_lab hi0 hi hk hk0))
        (ih _ (by omega) (by omega))

/-- `lab0` is invariant under everything fixing the base points `< i`, `1 ≤ i` -/
theorem inv0_of_fix : ∀ d i, i + d = 5 → 1 ≤ i → ∀ x ∈ Gp, (∀ j < i, app x j = j) → Inv0 x := by
  intro d
  induction d with
  | zero =>
    intro i hi _ x hx hf
    obtain rfl : i = 5 := by omega
    rw [base_Gp x hx hf]
    exact Inv0_one
  | succ d ih =>
    intro i hi h1 x hx hf
    obtain ⟨k, hk, hfix, himg⟩ := cover_Gp i (by omega) x hx hf
    set τ := HD.tau Gp i k with hτ
    have hτG : τ ∈ Gp := (HD.tauF_mem HD_facts (by omega) k k hk le_rfl).1
    have hτi : Inv0 τ := tau_inv0 (by omega) (by omega) k k hk le_rfl
    have hx' : τ⁻¹ * x ∈ Gp := Gp.mul_mem (Gp.inv_mem hτG) hx
    have hf' : ∀ j < i + 1, app (τ⁻¹ * x) j = j := by
      intro j hj
      rw [app_mul]
      by_cases hji : j = i
      · subst hji
        rw [← himg, app_inv_app]
      · have hj' : j < i := by omega
        have e1 : app τ⁻¹ j = j := by
          have := app_inv_app τ j
          rwa [hfix j hj'] at this
        rw [hf j hj', e1]
    have := ih (i + 1) (by omega) (by omega) _ hx' hf'
    have hx_eq : x = τ * (τ⁻¹ * x) := by group
    rw [hx_eq]
    exact Inv0_mul hτi this

theorem inv0_stab {x : P 2058} (hx : x ∈ Gp) (h0 : app x 0 = 0) : Inv0 x :=
  inv0_of_fix 4 1 (by norm_num) le_rfl x hx (fun j hj => by
    obtain rfl : j = 0 := by omega
    exact h0)

theorem tev_tau {i : ℕ} (hi : i < 5) {k : ℕ} (hk : k < HD.cnt i) :
    (∀ p < 2058, HD.tev i k p = app (HD.tau Gp i k) p) ∧
    (∀ p < 2058, HD.tinv i k p = app (HD.tau Gp i k)⁻¹ p) :=
  ⟨(HD.tauF_mem HD_facts hi k k hk le_rfl).2.1, (HD.tauF_mem HD_facts hi k k hk le_rfl).2.2⟩

theorem pos0_spec {p : ℕ} (hp : p < 2058) :
    posH 0 p < HD.cnt 0 ∧ app (HD.tau Gp 0 (posH 0 p)) 0 = p := by
  have := pos0OK_true
  unfold pos0OK at this
  rw [List.all_eq_true] at this
  have h2 := this p (List.mem_range.2 hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  refine ⟨h2.1, ?_⟩
  rw [← (tev_tau (by norm_num) h2.1).1 0 (by norm_num)]
  exact h2.2

theorem labH_inv : ∀ σ ∈ Gp, ∀ p q : ℕ, p < 2058 → q < 2058 →
    labH (app σ p) (app σ q) = labH p q := by
  intro σ hσ p q hp hq
  have hσp : app σ p < 2058 := app_lt σ hp
  obtain ⟨hk, hkp⟩ := pos0_spec hp
  obtain ⟨hk', hkp'⟩ := pos0_spec hσp
  set τ := HD.tau Gp 0 (posH 0 p)
  set τ' := HD.tau Gp 0 (posH 0 (app σ p))
  have hτG : τ ∈ Gp := (HD.tauF_mem HD_facts (by norm_num) _ _ hk le_rfl).1
  have hτG' : τ' ∈ Gp := (HD.tauF_mem HD_facts (by norm_num) _ _ hk' le_rfl).1
  have hs : τ'⁻¹ * σ * τ ∈ Gp := Gp.mul_mem (Gp.mul_mem (Gp.inv_mem hτG') hσ) hτG
  have hs0 : app (τ'⁻¹ * σ * τ) 0 = 0 := by
    rw [app_mul, app_mul, hkp, ← hkp', app_inv_app]
  have hinv := inv0_stab hs hs0
  unfold labH
  rw [(tev_tau (by norm_num) hk).2 q hq, (tev_tau (by norm_num) hk').2 _ (app_lt σ hq)]
  have hr : app τ⁻¹ q < 2058 := app_lt _ hq
  have := hinv _ hr
  have e : app (τ'⁻¹ * σ * τ) (app τ⁻¹ q) = app τ'⁻¹ (app σ q) := by
    rw [app_mul, app_mul, app_app_inv]
  rw [e] at this
  exact this

end CFSG.LeanEval.Ore.HeC
