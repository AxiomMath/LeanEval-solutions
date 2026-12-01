module

public import LeanEval.Ore.Sporadic.CertKitBig.Defs

/-!
# CertKitBig: a transporter is `Good` (labelling invariance)
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- A transporter `y ∈ Gp` with `y g = g2 y` is good (respects labels and fixed-point profiles). -/
theorem good_of_comm {Gp : Subgroup (P n)} {g g2 : P n} {c : Cfg n m X}
    (S : Setup Gp g g2 c) {y : P n} (hy : y ∈ Gp) (h : y * g = g2 * y) :
    Good m c.FXs c.lab g g2 y := by
  have hmn := S.hmn
  have hpow : ∀ e : ℕ, y * g ^ e = g2 ^ e * y := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, ← h]
  have hcomm : ∀ e : ℕ, ∀ k, app y (app (g ^ e) k) = app (g2 ^ e) (app y k) := by
    intro e k
    rw [← app_mul, ← app_mul, hpow]
  have hpow' : ∀ e : ℕ, g ^ e * y⁻¹ = y⁻¹ * g2 ^ e := by
    intro e
    calc g ^ e * y⁻¹ = y⁻¹ * (y * g ^ e) * y⁻¹ := by group
      _ = y⁻¹ * (g2 ^ e * y) * y⁻¹ := by rw [hpow e]
      _ = y⁻¹ * g2 ^ e := by group
  refine ⟨fun i hi => ⟨fun e k hk => ?_, fun e => ?_⟩, fun j hj => ?_⟩
  · have hi' : i < n := by omega
    have hk' : k < n := by omega
    have h1 := S.lab_inv y hy (app (g ^ e) i) k (app_lt _ hi') hk'
    have h2 := S.lab_inv y hy (app (g ^ e) k) i (app_lt _ hk') hi'
    rw [hcomm] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · have hi' : i < n := by omega
    refine Finset.sum_nbij' (fun z => app y⁻¹ z) (fun z => app y z) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨app_lt _ ha.1, ?_⟩
      have := congrArg (fun w => app w a) (hpow' e)
      simp only [app_mul] at this
      rw [this, ha.2]
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz ⊢
      refine ⟨app_lt _ hz.1, ?_⟩
      have := congrArg (fun w => app w z) (hpow e)
      simp only [app_mul] at this
      rw [← this, hz.2]
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      exact app_app_inv y a
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz
      exact app_inv_app y z
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have := S.lab_inv y hy (app y⁻¹ a) i (app_lt _ ha.1) hi'
      rw [app_app_inv] at this
      rw [this]
  · have := hcomm 1 j
    simpa using this


/-- A label table invariant under two generators is invariant under every element of the subgroup they generate. -/
theorem lab_inv_of_gens {A B : P n} (L : ℕ → ℕ → ℕ)
    (hA : ∀ p q, p < n → q < n → L (app A p) (app A q) = L p q)
    (hB : ∀ p q, p < n → q < n → L (app B p) (app B q) = L p q) :
    ∀ σ ∈ Subgroup.closure ({A, B} : Set (P n)), ∀ p q, p < n → q < n →
      L (app σ p) (app σ q) = L p q := by
  intro σ hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hA
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hB
  | one => intro p q _ _; simp [app_one]
  | mul x y _ _ hx hy =>
    intro p q hp hq
    rw [app_mul, app_mul, hx _ _ (app_lt y hp) (app_lt y hq), hy _ _ hp hq]
  | inv x _ hx =>
    intro p q hp hq
    have := hx (app x⁻¹ p) (app x⁻¹ q) (app_lt _ hp) (app_lt _ hq)
    rw [app_app_inv, app_app_inv] at this
    exact this.symm

end CFSG.LeanEval.Ore.CertKitBig
