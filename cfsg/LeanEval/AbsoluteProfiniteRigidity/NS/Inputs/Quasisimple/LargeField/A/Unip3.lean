module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.SurClasses
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.SurTw
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.U3.Layer3

/-!
# Node `lf-A3`: `U₃` (NS2 Lemma "g0" and Lemma "U3")

Statement: `L` automorphisms `conj(diag η_i) σ_i τ^{ε_i}` plus one more, `conj(u) conj(diag η_0) σ_0 τ^{ε_0}`
with `u ∈ U₊` (Lemma g0: `u` makes `g = (u η γ)(η γ)⁻¹` *proper*: `g_{i,i+1} ≠ 0`; with `q₀ = 1` this
is simply `u = [v, h(λ)⁻¹]`, `v = ∏ x_{i,i+1}(1)`, `h(λ)` the torus element with `μ = λ^{1 - σ^{-1}} ≠ 1`...
see NS2 for `q₀ = 1`; for `q₀ = 1` one may replace by any `u` with `[u, ·]` proper).
Odd layers `k ≥ 3`: `η_i = diag(λ_i,1,λ_i,1,…)` (resp. the symmetric variant for `s` even),
`sur_classes` with classes `±`; even layers: induction on odd `k`, mod `U_{k+2}`, using the linear map
`[-, g] : U_k/U_{k+1} → U_{k+1}/U_{k+2}`, bidiagonal with nonzero entries `g_{i,i+1}`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem conj_pres {n : ℕ} {K : Type} [Field K] {m : ℕ} {u : SL n K} (hu : u ∈ Uplus n K) {x : SL n K} (hx : x ∈ Ulay n K m) :
    MulAut.conj u x ∈ Ulay n K m := by
  have := conj_mem_Ulay (inv_mem hu) hx
  simpa [MulAut.conj_apply] using this

theorem unip3 : ∃ K₁ L : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Finite K], K₁ < Nat.card K →
    ∀ (σ : Fin (L + 1) → (K ≃+* K)) (ε : Fin (L + 1) → ℕ), (∀ i, ε i ≤ 1) →
    ∃ (η : Fin (L + 1) → Fin n → Kˣ) (u : Fin (L + 1) → SL n K), (∀ i, u i ∈ Uplus n K) ∧
      ∀ b ∈ Ulay n K 3, ∃ x : Fin (L + 1) → SL n K, (∀ i, x i ∈ Ulay n K 3) ∧
        b = prodFin fun i => twComm (MulAut.conj (u i) * slConjD (η i) *
          (slFld (σ i) * slTau n K ^ ε i)) (x i) := by
  obtain ⟨K₀, L, hsur⟩ := sur_tw
  refine ⟨K₀, L, fun n K _ _ hK σ ε hε => ?_⟩
  obtain ⟨lam, hne, hlam⟩ := hsur K hK (fun j => σ j.succ)
    (fun j b => if ε j.succ = 0 then 1 else if b.2 then 1 else -1) (by
      intro j b; split_ifs <;> simp)
  set lu : Fin L → Kˣ := fun j => Units.mk0 (lam j) (hne j) with hlu
  set η : Fin (L + 1) → Fin n → Kˣ := etas n lu with hη
  set u : Fin (L + 1) → SL n K := Fin.cons (uS n K) (fun _ => 1) with hu
  have hu1 : ∀ i, u i ∈ Uplus n K := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hu, Fin.cons_zero]; exact uS_mem
    · simp only [hu, Fin.cons_succ]; exact one_mem _
  refine ⟨η, u, hu1, ?_⟩
  set β : Fin (L + 1) → MulAut (SL n K) := fun i => u3_bet n K (u i) (η i) (σ i) (ε i) with hβdef
  have hβ : ∀ i, ∀ m, ∀ x ∈ Ulay n K m, β i x ∈ Ulay n K m := by
    intro i m x hx
    simp only [hβdef]
    rw [bet_apply]
    exact conj_pres (hu1 i) (hat_mem _ _ _ hx)
  have hmain := induct_layers β hβ (by
    intro k hk3 hkodd b hb
    have hk2 : 2 ≤ k := by omega
    refine step_of_linear β hβ hk2
      (fun i v => (actv (η i) (σ i) (ε i) k v,
        if i = 0 then Du n K k (actv (η i) (σ i) (ε i) k v) else 0)) ?_ ?_ b hb
    · intro i t
      have hx := Pel_mem_Ulay (n := n) (K := K) (k := k) (by omega) t 0
      have hL := L2_Pel_zero (n := n) (K := K) hk2 t
      induction i using Fin.cases with
      | zero =>
        have e : β 0 = u3_bet n K (uS n K) (η 0) (σ 0) (ε 0) := by simp [hβdef, hu]
        rw [e, L2_bet_uS hk2 _ _ (hε 0) hx, hL]
        refine Prod.ext rfl ?_
        funext a
        simp [actv_zero]
      | succ j =>
        have e : β j.succ = u3_bet n K 1 (η j.succ) (σ j.succ) (ε j.succ) := by simp [hβdef, hu]
        rw [e, L2_bet_one hk2 _ _ (hε j.succ) hx, hL]
        simp [actv_zero, Fin.succ_ne_zero]
    · intro b1 b2 hb1 hb2
      exact hsolve_concrete σ ε lu hlam hk3 hkodd b1 b2 hb1 hb2)
  intro b hb
  obtain ⟨x, hx, hbx⟩ := hmain b hb
  exact ⟨x, hx, hbx⟩

end NikolovSegal.Quasisimple.LargeField.A
