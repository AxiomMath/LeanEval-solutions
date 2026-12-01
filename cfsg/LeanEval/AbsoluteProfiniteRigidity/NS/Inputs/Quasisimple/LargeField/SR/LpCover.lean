module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame

/-!
# Node `lf-SR-lp`: products of sets and `StdCover` of a product of sets

`lp [T₁,…,T_n] = T₁ * ⋯ * T_n` (pointwise, `lp [] = {1}`); `StdCover` of the product is the sum of
the lengths; `AutCover` for the whole group follows when `lp Ts = univ`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open Pointwise NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A

universe u
variable {G : Type u} [Group G]

/-- Product of a list of sets. -/
@[expose] def lp : List (Set G) → Set G
  | [] => {1}
  | T :: Ts => T * lp Ts

theorem lp_nil : lp ([] : List (Set G)) = {1} := rfl

theorem lp_cons (T : Set G) (Ts : List (Set G)) : lp (T :: Ts) = T * lp Ts := rfl

theorem lp_append (A B : List (Set G)) : lp (A ++ B) = lp A * lp B := by
  induction A with
  | nil => simp [lp_nil]
  | cons T A ih => rw [List.cons_append, lp_cons, ih, lp_cons, mul_assoc]

theorem lp_mono {A B : List (Set G)} (h : List.Forall₂ (· ⊆ ·) A B) : lp A ⊆ lp B := by
  induction h with
  | nil => exact subset_rfl
  | cons hab _ ih => exact Set.mul_subset_mul hab ih

theorem one_mem_lp {Ts : List (Set G)} (h : ∀ T ∈ Ts, (1 : G) ∈ T) : (1 : G) ∈ lp Ts := by
  induction Ts with
  | nil => exact rfl
  | cons T Ts ih =>
    rw [lp_cons]
    exact ⟨1, h T (by simp), 1, ih (fun T' hT' => h T' (by simp [hT'])), by simp⟩

theorem sr_stdCover_mul2 {𝒜 : Set (MulAut G)} {A B : Set G} {L₁ L₂ : ℕ} (hA : StdCover A 𝒜 L₁)
    (hB : StdCover B 𝒜 L₂) : StdCover (A * B) 𝒜 (L₁ + L₂) := by
  intro γ hγ
  obtain ⟨c₁, h₁⟩ := hA (fun l => γ (Fin.castAdd L₂ l)) (fun l => hγ _)
  obtain ⟨c₂, h₂⟩ := hB (fun l => γ (Fin.natAdd L₁ l)) (fun l => hγ _)
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have e : (fun i => MulAut.conj (Fin.append c₁ c₂ i) * γ i) =
      Fin.append (fun l => MulAut.conj (c₁ l) * γ (Fin.castAdd L₂ l))
        (fun l => MulAut.conj (c₂ l) * γ (Fin.natAdd L₁ l)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e]
  exact h₁.mul h₂

theorem sr_stdCover_one {𝒜 : Set (MulAut G)} : StdCover ({1} : Set G) 𝒜 0 := by
  intro γ _
  refine ⟨fun i => i.elim0, ?_⟩
  intro g hg
  exact ⟨fun i => i.elim0, fun i => i.elim0, by rw [Set.mem_singleton_iff.1 hg]; simp [prodFin]⟩

theorem stdCover_lp {𝒜 : Set (MulAut G)} {L : ℕ} :
    ∀ Ts : List (Set G), (∀ T ∈ Ts, StdCover T 𝒜 L) → StdCover (lp Ts) 𝒜 (Ts.length * L)
  | [], _ => by simpa [lp_nil] using sr_stdCover_one
  | T :: Ts, h => by
    have h1 := sr_stdCover_mul2 (h T (by simp)) (stdCover_lp Ts (fun T' hT' => h T' (by simp [hT'])))
    rw [lp_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact h1

end NikolovSegal.Quasisimple.LargeField.SR
