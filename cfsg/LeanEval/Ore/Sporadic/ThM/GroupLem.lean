module

public import LeanEval.Ore.Sporadic.ThM.CentImg
public import LeanEval.Ore.Sporadic.ThM.Rep

/-!
# Th, Ore: order bounds for subgroups of `C_{A9}(ḡ)` that miss one element
-/

public section

namespace CFSG.LeanEval.Ore.ThM

open Equiv

section Gp

variable {Γ : Type*} [Group Γ] [Finite Γ]

theorem index_ge_two {R : Subgroup Γ} {x : Γ} (hx : x ∉ R) : 2 ≤ R.index := by
  have h0 : R.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : R.index ≠ 1 := fun h => hx ((Subgroup.index_eq_one.1 h) ▸ Subgroup.mem_top x)
  omega

theorem sub_card_le_half (b : ℕ) (hN : Nat.card Γ ≤ 2 * b) {x : Γ} {R : Subgroup Γ}
    (hx : x ∉ R) : Nat.card R ≤ b := by
  have h2 := index_ge_two hx
  have h := Subgroup.index_mul_card R
  nlinarith

theorem sub_card_le_third (hN : Nat.card Γ = 81) {x : Γ} {R : Subgroup Γ}
    (hx : x ∉ R) : Nat.card R ≤ 27 := by
  have h2 := index_ge_two hx
  have h := Subgroup.index_mul_card R
  have hd : R.index ∣ 81 := hN ▸ Subgroup.index_dvd_card R
  have h3 : 3 ≤ R.index := by
    by_contra hc
    have : R.index = 2 := by omega
    rw [this] at hd
    omega
  nlinarith

theorem sub_card_le_order3 (hN : Nat.card Γ = 54) {x : Γ} (hx3 : x ^ 3 = 1) {R : Subgroup Γ}
    (hx : x ∉ R) : Nat.card R ≤ 18 := by
  have h2 := index_ge_two hx
  have h := Subgroup.index_mul_card R
  have h3 : 3 ≤ R.index := by
    by_contra hc
    have hi : R.index = 2 := by omega
    haveI : R.Normal := Subgroup.normal_of_index_eq_two hi
    have hsq : ∀ g : Γ, g ^ 2 ∈ R := fun g => hi ▸ Subgroup.pow_index_mem R g
    apply hx
    have : x = (x ^ 2) ^ 2 := by
      calc x = x * x ^ 3 := by rw [hx3, mul_one]
        _ = (x ^ 2) ^ 2 := by group
    rw [this]
    exact hsq _
  nlinarith

end Gp

/-- the sign homomorphism splits the `S9`-centraliser into at most two cosets of the `A9`-centraliser -/
theorem card_alt_cent_ge (σ : Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9)) :
    Nat.card (Subgroup.centralizer {σ}) ≤
      2 * Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) := by
  set C : Subgroup (Perm (Fin 9)) := Subgroup.centralizer {σ}
  let ψ : C →* ℤˣ := Perm.sign.comp C.subtype
  have hker : Nat.card ψ.ker ≤
      Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) := by
    refine Nat.card_le_card_of_injective (fun c => ⟨⟨c.1.1, Perm.mem_alternatingGroup.2
      (MonoidHom.mem_ker.1 c.2)⟩, ?_⟩) ?_
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 c.1.2)
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun u => u.1.1) hab))
  have hrange : Nat.card ψ.range ≤ 2 := by
    have : Nat.card ψ.range ≤ Nat.card Bool := by
      refine Nat.card_le_card_of_injective (fun r => decide (r.1 = 1)) ?_
      intro a b hab
      apply Subtype.ext
      rcases Int.units_eq_one_or a.1 with ha | ha <;> rcases Int.units_eq_one_or b.1 with hb | hb <;>
        simp_all
    simpa using this
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at h
  calc Nat.card C = Nat.card ψ.range * Nat.card ψ.ker := h
    _ ≤ 2 * Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) :=
        Nat.mul_le_mul hrange hker

/-- exact order of the `A9`-centraliser when an odd permutation centralises -/
theorem altE2 (ls : List (List (Fin 9))) (c nA : ℕ) (τ : Equiv.Perm (Fin 9))
    (hτ : Equiv.Perm.sign τ = -1) (hcomm : τ * (ls.map List.formPerm).prod = (ls.map List.formPerm).prod * τ)
    (hnd : ∀ l ∈ ls, l.Nodup ∧ 2 ≤ l.length)
    (hd : (ls.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hc : Nat.factorial (Fintype.card (Fin 9) - (ls.map List.length).sum) * (ls.map List.length).prod *
      ∏ n ∈ (ls.map List.length).toFinset, Nat.factorial ((ls.map List.length).count n) = c)
    (h2 : c = 2 * nA) :
    ∀ hσ : (ls.map List.formPerm).prod ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨(ls.map List.formPerm).prod, hσ⟩ : alternatingGroup (Fin 9))}) = nA := by
  intro hσ
  have h1 := card_alt_cent_half _ hσ τ hτ hcomm
  have h3 := card_alt_cent_ge _ hσ
  rw [card_cent_perm9 ls c hnd hd hc] at h1 h3
  omega

end CFSG.LeanEval.Ore.ThM
