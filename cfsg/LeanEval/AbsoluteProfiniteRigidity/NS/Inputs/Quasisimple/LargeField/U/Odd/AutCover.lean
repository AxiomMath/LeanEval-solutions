module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Cover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.StdForm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.QSU
public import CFSG.LieType.Steinberg.CentralExt.SUOddClosed

/-!
# `AutCover` for the odd special unitary group `UO` and for perfect covers of `PSU_{2m+3}` (node `lfUO-main`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
  NikolovSegal.Quasisimple.LargeField.A CFSG.LieType.BorelTits
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.U (uh_pcov CentrallyClosed su_lift_aut su_exists_cover
  su_autCover_of_cover)
open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Unitary

open Pointwise in
theorem pcovO_univ : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ, 2 ≤ m →
    PCovO hσ (Set.univ : Set (UO σ (Fin (m + 1)))) L := by
  obtain ⟨K₁, L₁, h₁⟩ := pcovO_plus
  obtain ⟨K₂, L₂, h₂⟩ := pcovO_minus
  obtain ⟨K₃, L₃, h₃⟩ := uh_pcov
  refine ⟨max K₁ (max K₂ K₃), L₂ + L₁ + L₂ + L₃, fun F _ _ σ hσ hK m hm => ?_⟩
  have k1 : K₁ < Nat.card F := lt_of_le_of_lt (le_max_left _ _) hK
  have k2 : K₂ < Nat.card F := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hK
  have k3 : K₃ < Nat.card F := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK
  have P := h₁ F σ hσ k1 m
  have M := h₂ F σ hσ k2 m
  have H := pcov_eps hσ (h₃ F σ hσ k3 m hm)
  have := (((M.mul hσ P).mul hσ M).mul hσ H)
  refine this.mono hσ fun g _ => ?_
  obtain ⟨w₁, T₁, h₁', v, S, h₂', w₂, T₂, h₃', k, rfl⟩ := decomp hσ g
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨w₁, T₁, h₁', rfl⟩ ⟨v, S, h₂', rfl⟩)
    ⟨w₂, T₂, h₃', rfl⟩) ⟨k, trivial, rfl⟩

theorem uo_autCover : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime] [CharP K p],
    ∀ (hK : Nat.card K = (p ^ f) ^ 2), K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    AutCover (UO (unitaryInvolution K p f) (Fin (m + 1))) L := by
  obtain ⟨K₀, L, h⟩ := pcovO_univ
  refine ⟨K₀, L, fun K _ _ p f _ _ hK hK₀ m hm => ?_⟩
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  have hP := h K (unitaryInvolution K p f) hσ hK₀ m hm
  refine autCover_of_standard (Set.range (stdAutO hσ.invol)) (fun β => ?_) L (fun γ hγ => ?_)
  · obtain ⟨g, π, hβ⟩ := uo_std_form hK (k := m + 1) (by omega) (by
      intro h; have := congrArg Prod.fst h; simp at this; omega) β
    exact ⟨g, _, ⟨π, rfl⟩, hβ⟩
  · choose π hπ using hγ
    obtain ⟨c, hc⟩ := hP π
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, -, hx⟩ := hc g trivial
    refine ⟨x, ?_⟩
    simpa [← hπ] using hx


universe u w

theorem su_centrallyClosed_odd {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = (p ^ f) ^ 2) (hf : 1 ≤ f) {n : ℕ} (hn : 3 ≤ n) (ho : ¬ Even n)
    (hq : (n, p ^ f) ≠ (3, 2)) : CentrallyClosed.{w} (StatedSU n (p ^ f) K) := by
  intro E _ _ π hπ hcen
  let e : Shrink.{0} E ≃* E := Shrink.mulEquiv
  haveI : Finite (Shrink.{0} E) := inferInstance
  have hker : (π.comp e.toMonoidHom).ker ≤ Subgroup.center (Shrink.{0} E) := by
    intro x hx
    have hx' : e x ∈ Subgroup.center E := hcen hx
    rw [Subgroup.mem_center_iff] at hx' ⊢
    intro y
    apply e.injective
    rw [map_mul, map_mul]
    exact hx' (e y)
  obtain ⟨s, hs⟩ := CFSG.LieType.Steinberg.CentralExt.SUOdd.statedSU_odd_exists_section_of_central hK hf
    hn ho hq (π := π.comp e.toMonoidHom) (hπ.comp e.surjective) hker
  exact ⟨e.toMonoidHom.comp s, fun g => hs g⟩

theorem statedSU_odd_autCover : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    AutCover (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) L := by
  obtain ⟨K₀, L, h⟩ := uo_autCover
  refine ⟨K₀, L, fun K _ _ p f _ _ hK hK₀ m hm => ?_⟩
  exact AutCover.of_mulEquiv ((uoSU (unitaryInvolution K p f) (m + 1)).trans
    (equivStatedSU hK ((m + 1) + 1 + (m + 1)))) (h K p f hK hK₀ m hm)

/-- Large-field `AutCover` for every finite perfect `S` with `S/Z(S) ≃* PSU_{2m+3}(K)`, `m ≥ 2`. -/
theorem qs_su_odd_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K → ∀ m : ℕ, 2 ≤ m →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K)) →
      AutCover S M := by
  obtain ⟨K₀, M, h⟩ := statedSU_odd_autCover
  refine ⟨max K₀ 16, M, fun K _ _ p f _ _ hK hK₀ m hm S _ _ hperf e => ?_⟩
  have hKc : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK₀
  have h16 : 16 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK₀
  have hf : 1 ≤ f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    subst hf0
    simp at hK
    omega
  have hq4 : 4 ≤ p ^ f := by
    by_contra hlt
    push Not at hlt
    have : (p ^ f) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hn : 3 ≤ (m + 1) + 1 + (m + 1) := by omega
  have ho : ¬ Even ((m + 1) + 1 + (m + 1)) := by
    rw [Nat.not_even_iff_odd]; exact ⟨m + 1, by omega⟩
  have hq : ((m + 1) + 1 + (m + 1), p ^ f) ≠ (3, 2) := by
    intro h; have := congrArg Prod.fst h; simp at this; omega
  have hsecu : CentrallyClosed.{u} (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) :=
    su_centrallyClosed_odd (K := K) (p := p) (f := f) hK hf hn ho hq
  have hsec0 : CentrallyClosed.{0} (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) :=
    su_centrallyClosed_odd (K := K) (p := p) (f := f) hK hf hn ho hq
  have hperfG : commutator (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) = ⊤ :=
    (CFSG.LieType.Steinberg.CentralExt.SUOdd.isPerfect_statedSU_odd hK hn hq).commutator_eq_top
  let Z := (StatedScalars (Fin ((m + 1) + 1 + (m + 1))) K).subgroupOf
    (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K)
  let q := QuotientGroup.mk' Z
  have hker : q.ker ≤ Subgroup.center (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) := by
    rw [QuotientGroup.ker_mk']
    exact statedScalars_subgroupOf_le_center _ _
  obtain ⟨Φ, hΦ, hΦe⟩ := su_exists_cover (G := StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) hsecu q
    (QuotientGroup.mk'_surjective _) hker hperf e
  have hkerΦ : Φ.ker ≤ Subgroup.center (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) := by
    intro g hg
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact hker (by exact this.symm)
  exact su_autCover_of_cover (h K p f hK hKc m hm) Φ hΦ (su_lift_aut hsec0 hperfG Φ hΦ hkerΦ)

end NikolovSegal.Quasisimple.LargeField.UO
