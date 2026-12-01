module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.SmallLevi
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.AutCover
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.QSUCat

/-!
# `SU_3`, `SU_4`, `SU_5` over large fields (node `lfU-small`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary CFSG.LieType.BorelTits
  CFSG.LieType.Universal.Unitary CFSG.Open CFSG.Assembly.LowTwoRank
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

universe u

theorem uh_autCover_of_pcov {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = (p ^ f) ^ 2) {m : ℕ} (hm : 1 ≤ m) {L : ℕ}
    (hP : PCov (isUnitaryInvolution_unitaryInvolution hK) (Set.univ : Set
        (UH (unitaryInvolution K p f) (Fin (m + 1)))) L) :
    AutCover (UH (unitaryInvolution K p f) (Fin (m + 1))) L := by
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  refine autCover_of_standard (Set.range (stdAut' hσ)) (fun β => ?_) L (fun γ hγ => ?_)
  · obtain ⟨g, π, hβ⟩ := uh_std_form hK hm β
    exact ⟨g, _, ⟨π, rfl⟩, hβ⟩
  · choose π hπ using hγ
    obtain ⟨c, hc⟩ := hP π
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, -, hx⟩ := hc g trivial
    refine ⟨x, ?_⟩
    simpa [← hπ] using hx

theorem uo_autCover_of_pcov {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = (p ^ f) ^ 2) (hq : p ^ f ≠ 2) {m : ℕ} {L : ℕ}
    (hP : UO.PCovO (isUnitaryInvolution_unitaryInvolution hK)
        (Set.univ : Set (UO.UO (unitaryInvolution K p f) (Fin (m + 1)))) L) :
    AutCover (UO.UO (unitaryInvolution K p f) (Fin (m + 1))) L := by
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  refine autCover_of_standard (Set.range (UO.stdAutO hσ.invol)) (fun β => ?_) L (fun γ hγ => ?_)
  · obtain ⟨g, π, hβ⟩ := UO.uo_std_form hK (k := m + 1) (by omega) (by
      intro h; have h1 := congrArg Prod.snd h; have h2 := congrArg Prod.fst h; simp at h1 h2
      exact hq h1) β
    exact ⟨g, _, ⟨π, rfl⟩, hβ⟩
  · choose π hπ using hγ
    obtain ⟨c, hc⟩ := hP π
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, -, hx⟩ := hc g trivial
    refine ⟨x, ?_⟩
    simpa [← hπ] using hx

open Pointwise in
theorem pcovO_univ_of {F : Type} [Field F] {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) {m : ℕ}
    {L₁ L₂ L₃ : ℕ} (hP : UO.PCovO hσ (UO.PUset hσ m) L₁) (hM : UO.PCovO hσ (UO.PLset hσ m) L₂)
    (hH : PCov hσ (Set.univ : Set (UH σ (Fin (m + 1)))) L₃) :
    UO.PCovO hσ (Set.univ : Set (UO.UO σ (Fin (m + 1)))) (L₂ + L₁ + L₂ + L₃) := by
  have H := UO.pcov_eps hσ hH
  have := (((hM.mul hσ hP).mul hσ hM).mul hσ H)
  refine this.mono hσ fun g _ => ?_
  obtain ⟨w₁, T₁, h₁', v, S, h₂', w₂, T₂, h₃', k, rfl⟩ := UO.decomp hσ g
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨w₁, T₁, h₁', rfl⟩ ⟨v, S, h₂', rfl⟩)
    ⟨w₂, T₂, h₃', rfl⟩) ⟨k, trivial, rfl⟩

theorem statedSU_autCover_four : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ)
    [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    AutCover (StatedSU ((1 + 1) + (1 + 1)) (p ^ f) K) L := by
  obtain ⟨K₀, L, h⟩ := uh_pcov_one
  refine ⟨K₀, L, fun K _ _ p f _ _ hK hK₀ => ?_⟩
  exact AutCover.of_mulEquiv ((uhSU (unitaryInvolution K p f) (1 + 1)).trans
    (equivStatedSU hK ((1 + 1) + (1 + 1)))) (uh_autCover_of_pcov hK le_rfl
      (h K (unitaryInvolution K p f) (isUnitaryInvolution_unitaryInvolution hK) hK₀))

theorem statedSU_autCover_three : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ)
    [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    AutCover (StatedSU ((0 + 1) + 1 + (0 + 1)) (p ^ f) K) L := by
  obtain ⟨K₀, L₀, h⟩ := uh_pcov_zero
  obtain ⟨K₁, L₁, h₁⟩ := UO.pcovO_plus
  obtain ⟨K₂, L₂, h₂⟩ := UO.pcovO_minus
  refine ⟨max (max K₀ (max K₁ K₂)) 4, L₂ + L₁ + L₂ + L₀, fun K _ _ p f _ _ hK hK₄ => ?_⟩
  have hK₀ : max K₀ (max K₁ K₂) < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK₄
  have h4 : 4 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK₄
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  have := pcovO_univ_of hσ (h₁ K _ hσ (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      hK₀) 0)
    (h₂ K _ hσ (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK₀) 0)
    (h K _ hσ (lt_of_le_of_lt (le_max_left _ _) hK₀))
  exact AutCover.of_mulEquiv ((UO.uoSU (unitaryInvolution K p f) (0 + 1)).trans
    (equivStatedSU hK ((0 + 1) + 1 + (0 + 1)))) (uo_autCover_of_pcov hK
        (by intro h2; rw [h2] at hK; omega) this)

theorem statedSU_autCover_five : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ)
    [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    AutCover (StatedSU ((1 + 1) + 1 + (1 + 1)) (p ^ f) K) L := by
  obtain ⟨K₀, L₀, h⟩ := uh_pcov_one
  obtain ⟨K₁, L₁, h₁⟩ := UO.pcovO_plus
  obtain ⟨K₂, L₂, h₂⟩ := UO.pcovO_minus
  refine ⟨max (max K₀ (max K₁ K₂)) 4, L₂ + L₁ + L₂ + L₀, fun K _ _ p f _ _ hK hK₄ => ?_⟩
  have hK₀ : max K₀ (max K₁ K₂) < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK₄
  have h4 : 4 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK₄
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  have := pcovO_univ_of hσ (h₁ K _ hσ (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      hK₀) 1)
    (h₂ K _ hσ (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK₀) 1)
    (h K _ hσ (lt_of_le_of_lt (le_max_left _ _) hK₀))
  exact AutCover.of_mulEquiv ((UO.uoSU (unitaryInvolution K p f) (1 + 1)).trans
    (equivStatedSU hK ((1 + 1) + 1 + (1 + 1)))) (uo_autCover_of_pcov hK
        (by intro h2; rw [h2] at hK; omega) this)


theorem qs_transfer {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p] {n M : ℕ}
    (hsecu : CentrallyClosed.{u} (StatedSU n (p ^ f) K))
    (hsec0 : CentrallyClosed.{0} (StatedSU n (p ^ f) K))
    (hperfG : commutator (StatedSU n (p ^ f) K) = ⊤) (hG : AutCover (StatedSU n (p ^ f) K) M)
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : S ⧸ Subgroup.center S ≃* StatedProj (StatedSU n (p ^ f) K)) : AutCover S M := by
  let Z := (StatedScalars (Fin n) K).subgroupOf (StatedSU n (p ^ f) K)
  let q := QuotientGroup.mk' Z
  have hker : q.ker ≤ Subgroup.center (StatedSU n (p ^ f) K) := by
    rw [QuotientGroup.ker_mk']
    exact statedScalars_subgroupOf_le_center _ _
  obtain ⟨Φ, hΦ, hΦe⟩ := su_exists_cover (G := StatedSU n (p ^ f) K) hsecu q
    (QuotientGroup.mk'_surjective _) hker hperf e
  have hkerΦ : Φ.ker ≤ Subgroup.center (StatedSU n (p ^ f) K) := by
    intro g hg
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact hker (by exact this.symm)
  exact su_autCover_of_cover hG Φ hΦ (su_lift_aut hsec0 hperfG Φ hΦ hkerΦ)

theorem qs_su_four : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSU ((1 + 1) + (1 + 1)) (p ^ f) K)) → AutCover S M :=
        by
  obtain ⟨K₀, M, h⟩ := statedSU_autCover_four
  refine ⟨max K₀ 16, M, fun K _ _ p f _ _ hK hK₀ S _ _ hperf e => ?_⟩
  have hKc : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK₀
  have h16 : 16 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK₀
  have hq : 4 ≤ p ^ f := by
    by_contra hlt
    push Not at hlt
    have : (p ^ f) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hn : 4 ≤ (1 + 1) + (1 + 1) := by omega
  have hev : Even ((1 + 1) + (1 + 1)) := ⟨2, rfl⟩
  exact qs_transfer (su_centrallyClosed.{u} (K := K) (p := p) (f := f) hK hev hn hq)
    (su_centrallyClosed.{0} (K := K) (p := p) (f := f) hK hev hn hq)
    (CFSG.LieType.Steinberg.CentralExt.SUClosed.isPerfect_statedSU hK hn).commutator_eq_top
    (h K p f hK hKc) hperf e

theorem qs_su_odd_small (m : ℕ) (hm : m ≤ 1) (hG : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K]
    (p f : ℕ)
    [Fact p.Prime] [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    AutCover (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K) L) :
    ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] (p f : ℕ) [Fact p.Prime]
    [CharP K p], Nat.card K = (p ^ f) ^ 2 → K₀ < Nat.card K →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSU ((m + 1) + 1 + (m + 1)) (p ^ f) K)) →
      AutCover S M := by
  obtain ⟨K₀, M, h⟩ := hG
  refine ⟨max K₀ 16, M, fun K _ _ p f _ _ hK hK₀ S _ _ hperf e => ?_⟩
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
    intro h; have := congrArg Prod.snd h; simp at this; omega
  exact qs_transfer (UO.su_centrallyClosed_odd.{u} (K := K) (p := p) (f := f) hK hf hn ho hq)
    (UO.su_centrallyClosed_odd.{0} (K := K) (p := p) (f := f) hK hf hn ho hq)
    (CFSG.LieType.Steinberg.CentralExt.SUOdd.isPerfect_statedSU_odd hK hn hq).commutator_eq_top
    (h K p f hK hKc) hperf e


open TauCeti in
/-- **Catalogue form for all `²A_r`, `r ≥ 2`**. -/
theorem qs_su_catalog_autCover_all : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedA r q → 2 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₁, M₁, h₁⟩ := qs_su_catalog_autCover.{u}
  obtain ⟨K₂, M₂, h₂⟩ := qs_su_odd_small.{u} 0 (by omega) statedSU_autCover_three
  obtain ⟨K₃, M₃, h₃⟩ := qs_su_four.{u}
  obtain ⟨K₄, M₄, h₄⟩ := qs_su_odd_small.{u} 1 (by omega) statedSU_autCover_five
  refine ⟨max K₁ (max K₂ (max K₃ K₄)), max M₁ (max M₂ (max M₃ M₄)),
    fun d r q hd hr hK S _ _ hperf e => ?_⟩
  have hbig : ∀ K', K' ≤ max K₁ (max K₂ (max K₃ K₄)) → K' < d.fieldOrder → True := fun _ _ _ =>
      trivial
  obtain ⟨K, _, _, p, f, _, _, hKc, hpf, ⟨g⟩⟩ := bridgeTwA d r q hd
  have hlt : ∀ K', K' ≤ max K₁ (max K₂ (max K₃ K₄)) → K' < Nat.card K := fun K' hK' => by
    rw [hKc]
    calc K' < d.fieldOrder := lt_of_le_of_lt hK' hK
      _ = p ^ f := hpf.symm
      _ ≤ (p ^ f) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with rfl | rfl | rfl | h5
  · exact (h₂ K p f hKc (hlt K₂ (by simp)) hperf (e.trans g)).mono (by simp)
  · exact (h₃ K p f hKc (hlt K₃ (by simp)) hperf (e.trans g)).mono (by simp)
  · exact (h₄ K p f hKc (hlt K₄ (by simp)) hperf (e.trans g)).mono (by simp)
  · exact (h₁ d r q hd h5 (lt_of_le_of_lt (le_max_left _ _) hK) hperf e).mono (by simp)

end NikolovSegal.Quasisimple.LargeField.U
