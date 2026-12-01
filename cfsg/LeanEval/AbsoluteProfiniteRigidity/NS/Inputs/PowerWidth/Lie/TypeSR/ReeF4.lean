module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.All
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeSR.Suzuki
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Sl2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Sz

/-!
# Ree groups `²F₄`: bounded `q`-power width (helper for `pw-lie-sr`)

`f4_decomp`: `²F₄(q) ⊆ ∏` of 29 sets, each a conjugate of the image of `SL₂(K)` or `Sz(K)`
(`f4_sl2_hom_pf`, `f4_sz_hom_pf`). Both have bounded `q`-power width (`sl_powWidth`, `suzuki_powWidth`),
hence so does `²F₄`.
-/

public noncomputable section

namespace NikolovSegal.PowerWidth

open Pointwise CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField.SR
  NikolovSegal.Quasisimple.LargeField

theorem lp_isPowProd {G : Type*} [Group G] {q W : ℕ} :
    ∀ (Ts : List (Set G)), (∀ T ∈ Ts, ∀ y ∈ T, IsPowProd q W y) →
      ∀ x ∈ lp Ts, IsPowProd q (Ts.length * W) x
  | [], _, x, hx => by
    rw [lp_nil, Set.mem_singleton_iff] at hx
    subst hx
    exact (IsPowProd.one q).mono (Nat.zero_le _)
  | T :: Ts, h, x, hx => by
    rw [lp_cons] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have h1 := h T (List.mem_cons_self) y hy
    have h2 := lp_isPowProd Ts (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')) z hz
    have := h1.mul h2
    rwa [List.length_cons, Nat.succ_mul, add_comm]

theorem pw_altL_mem {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (R : J4 → Subgroup (ReeTag.F4.reeGamma K a)) :
    ∀ (m : ℕ) (s : J4) (T : Set (ReeTag.F4.reeGamma K a)), T ∈ altL R s m → ∃ i, T = R i
  | 0, s, T, h => by simp [altL] at h
  | m + 1, s, T, h => by
    rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨s, rfl⟩
    · exact pw_altL_mem R m s.rev T h

theorem pw_altL_length {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (R : J4 → Subgroup (ReeTag.F4.reeGamma K a)) : ∀ (m : ℕ) (s : J4), (altL R s m).length = m
  | 0, s => rfl
  | m + 1, s => by
    rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl, List.length_cons,
      pw_altL_length R m s.rev]

theorem reeF4_powWidth (q : ℕ) (hq : 0 < q) :
    ∃ N K₀ : ℕ, ∀ (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime],
      1 ≤ a → Nat.card K = 2 ^ (2 * a + 1) → K₀ < Nat.card K →
        PowWidthLE (ReeTag.F4.reeGamma K a) q N := by
  obtain ⟨m₀, K₀', hSL⟩ := sl_powWidth q hq
  obtain ⟨N, Kz, hSz⟩ := suzuki_powWidth q hq
  refine ⟨(8 + 2 + 9 + 8 + 2) * max 32 N, max (K₀' 2) Kz, fun a K _ _ _ ha hK hKc x => ?_⟩
  obtain ⟨ι0, -, hF0⟩ := f4_sl2_hom_pf (a := a) (K := K) ha hK
  obtain ⟨ι1, -, hF1⟩ := f4_sz_hom_pf (a := a) (K := K) ha hK
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
  have w0 : ∀ y ∈ ((ι0.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a)),
      IsPowProd q (max 32 N) y := by
    rintro _ ⟨z, rfl⟩
    have := (hSL 2 K (Or.inr (Or.inr (by
      rw [hcard]; exact lt_of_le_of_lt (le_max_left _ _) hKc)))) z
    exact (this.map ι0).mono (le_max_left _ _)
  have w1 : ∀ y ∈ ((ι1.range : Subgroup _) : Set (ReeTag.F4.reeGamma K a)),
      IsPowProd q (max 32 N) y := by
    rintro _ ⟨z, rfl⟩
    have := hSz a K hK (lt_of_le_of_lt (le_max_right _ _) hKc) z
    exact (this.map ι1).mono (le_max_right _ _)
  obtain ⟨g, j, hg⟩ := f4_decomp hK ι0.range ι1.range hF0 hF1
  have hRi : ∀ i : Fin 2, ∀ y ∈ ((![ι0.range, ι1.range] i : Subgroup _) :
      Set (ReeTag.F4.reeGamma K a)), IsPowProd q (max 32 N) y := by
    intro i; fin_cases i
    · exact w0
    · exact w1
  have hall : ∀ T ∈ F4List ι0.range ι1.range g j, ∀ y ∈ T, IsPowProd q (max 32 N) y := by
    have hconj : ∀ k : Fin 8, ∀ y ∈ MulAut.conj (g k) '' ((![ι0.range, ι1.range] (j k) :
        Subgroup _) : Set (ReeTag.F4.reeGamma K a)), IsPowProd q (max 32 N) y := by
      rintro k _ ⟨z, hz, rfl⟩
      exact (hRi _ z hz).conj (g k)
    intro T hT
    unfold F4List at hT
    rcases List.mem_append.1 hT with hT | hT
    · rcases List.mem_append.1 hT with hT | hT
      · rcases List.mem_append.1 hT with hT | hT
        · rcases List.mem_append.1 hT with hT | hT
          · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hT
            exact hconj k
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
            rcases hT with rfl | rfl
            · exact w0
            · exact w1
        · obtain ⟨i, rfl⟩ := pw_altL_mem _ _ _ T hT
          by_cases hi : i.val = 0
          · simp only [hi, if_true]; exact w0
          · simp only [hi, if_false]; exact w1
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hT
        exact hconj k
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact w0
      · exact w1
  have hlen : (F4List ι0.range ι1.range g j).length = 8 + 2 + 9 + 8 + 2 := by
    simp [F4List, pw_altL_length]
  have := lp_isPowProd _ hall x (hg x)
  rwa [hlen] at this

end NikolovSegal.PowerWidth
