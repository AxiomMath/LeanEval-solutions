module

public import LeanEval.Ore.Lie.GLCore.Split3LmD

/-!
# Lm-stage of `split_three` (paper proof: `SPLIT3_PROOF.md` §1–§2, Prop 2.1)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Lm-stage** (`N ≥ 6`).  Given `x` satisfying `WGood`, there are functionals `ℓ` with (B1)–(B7). -/
theorem lm_stage [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (c0 : V) (r0 : Module.Dual K V) (x : Fin 2 → V) (hx : WGood A c0 r0 x) :
    ∃ ℓ : Fin 2 → Module.Dual K V, Adm (A : V →ₗ[K] V) c0 r0 x ℓ := by
  classical
  obtain ⟨ℓ0, h0⟩ := exists_dual_prescribed (shf (A : V →ₗ[K] V) 1) x hx.indep hx.v2
  set Y := Ysp (A : V →ₗ[K] V) x with hY
  have hMpos : 0 < Nat.card Y.dualAnnihilator := Nat.card_pos
  let s : Fin 4 → Set (Y.dualAnnihilator × Y.dualAnnihilator) :=
    fun i => if i = 0 then Bc A x ℓ0 c0 else if i = 1 then B4 A x ℓ0
      else if i = 2 then Bset A x ℓ0 1 else Bset A x ℓ0 (-1)
  have hρ1 := hr 1 (Or.inl rfl)
  have hρ2 := hr (-1) (Or.inr rfl)
  have hb1 := Bset_bound hK hN A c0 r0 x hx ℓ0 1 (Or.inl rfl) hρ1
  have hb2 := Bset_bound hK hN A c0 r0 x hx ℓ0 (-1) (Or.inr rfl) hρ2
  have hbc := Bc_bound hK A c0 r0 x hx ℓ0 h0
  have hb4 := B4_bound hK A c0 r0 x hx ℓ0 h0 hρ1
  obtain ⟨-, hr1⟩ := g_facts A c0 r0 x hx 1 (Or.inl rfl) hρ1
  obtain ⟨-, hr2⟩ := g_facts A c0 r0 x hx (-1) (Or.inr rfl) hρ2
  have hF1 := rank_sum_ge hK A
  have hnot : ¬ (finrank K ↥(Gsp (A : V →ₗ[K] V) 1 x) + 2 = finrank K V ∧
      finrank K ↥(Gsp (A : V →ₗ[K] V) (-1) x) + 2 = finrank K V) := by
    rintro ⟨h1, h2⟩
    have := hr1 h1
    have := hr2 h2
    omega
  have hsum : ∑ i, Nat.card (s i) < Nat.card (Y.dualAnnihilator × Y.dualAnnihilator) := by
    rw [Nat.card_prod, Fin.sum_univ_four]
    have hs : Nat.card (s 0) + Nat.card (s 1) + Nat.card (s 2) + Nat.card (s 3) =
        Nat.card (Bc A x ℓ0 c0) + Nat.card (B4 A x ℓ0) + Nat.card (Bset A x ℓ0 1) +
          Nat.card (Bset A x ℓ0 (-1)) := rfl
    rw [hs]
    rw [← sq]
    have hP : 0 < Nat.card Y.dualAnnihilator ^ 2 := by positivity
    generalize Nat.card Y.dualAnnihilator ^ 2 = P at *
    by_cases e1 : finrank K ↥(Gsp (A : V →ₗ[K] V) 1 x) + 2 = finrank K V
    · have e2 : ¬ finrank K ↥(Gsp (A : V →ₗ[K] V) (-1) x) + 2 = finrank K V :=
        fun e2 => hnot ⟨e1, e2⟩
      rw [if_pos e1] at hb1
      rw [if_neg e2] at hb2
      omega
    · rw [if_neg e1] at hb1
      by_cases e2 : finrank K ↥(Gsp (A : V →ₗ[K] V) (-1) x) + 2 = finrank K V
      · rw [if_pos e2] at hb2
        omega
      · rw [if_neg e2] at hb2
        omega
  obtain ⟨f, hf⟩ := exists_notMem_of_sum_lt s hsum
  have hP := mkL_presc (A : V →ₗ[K] V) x ℓ0 h0 f
  have hf0 : f ∉ Bc A x ℓ0 c0 := by simpa [s] using hf 0
  have hf1 : f ∉ B4 A x ℓ0 := by simpa [s] using hf 1
  have hf2 : f ∉ Bset A x ℓ0 1 := by simpa [s] using hf 2
  have hf3 : f ∉ Bset A x ℓ0 (-1) := by simpa [s] using hf 3
  refine ⟨mkL Y ℓ0 f, ?_⟩
  refine ⟨fun i j => (hP i j).1, fun i j => (hP i j).2, hx.b3, ?_, ?_, hx.b6, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hf1 (fun i v => hcon i v)
  · by_contra hcon
    push Not at hcon
    exact hf0 (fun i => hcon i)
  · intro ε hε
    have hnb : ¬ f ∈ Bset A x ℓ0 ε := by
      rcases hε with rfl | rfl
      · exact hf2
      · exact hf3
    have hcond : CondG (mkL Y ℓ0 f) (Gsp (A : V →ₗ[K] V) ε x) := not_not.mp hnb
    have h1 := finrank_Vp_inf_of_condG (mkL Y ℓ0 f) _ hcond
    have h2 := finrank_ker_le A ε x (mkL Y ℓ0 f) (fun i j => (hP i j).1)
    omega

end CFSG.LeanEval.Ore.GLCore
