module

public import CFSG.Alternating.Multipliers.Main
public import CFSG.RankThree.PerfectCover.HopfCentralCoversLift
public import CFSG.RankThree.PerfectCover.HopfCentralCoversSetup

/-!
# `δ*` for alternating groups, universe-`0` core (node `qs-dstar-altcover`)

If `p₀ : S₀ → A_n` (`n ≥ 8`) is a perfect central extension with `|ker p₀| = 2`, then some
commutator
`⁅a, b⁆` of `S₀` is a non-trivial element of `ker p₀` (the lifts of `(12)(34)`, `(13)(24)`).
The group `Spin.E` of the corpus is used as a model and `exists_lift_of_odd_index` transfers the
witness.
-/

public section

namespace NikolovSegal.Quasisimple.DStarAlt

open Subgroup Equiv Equiv.Perm CFSG.Alternating.Multipliers CFSG.Alternating.Multipliers.Spin
  CFSG.RankThree.PerfectCover
open scoped commutatorElement

theorem commutator_mul_central {G : Type*} [Group G] {g h c d : G} (hc : c ∈ center G)
    (hd : d ∈ center G) : ⁅g * c, h * d⁆ = ⁅g, h⁆ := by
  have hcx : ∀ x : G, c * x * c⁻¹ = x := fun x => by
    rw [mul_inv_eq_iff_eq_mul]; exact (mem_center_iff.mp hc x).symm
  have hdx : ∀ x : G, d * x * d⁻¹ = x := fun x => by
    rw [mul_inv_eq_iff_eq_mul]; exact (mem_center_iff.mp hd x).symm
  have e1 : ⁅g * c, h * d⁆ = g * (c * (h * d) * c⁻¹) * g⁻¹ * (h * d)⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [e1, hcx]
  have e2 : g * (h * d) * g⁻¹ * (h * d)⁻¹ = g * h * (d * g⁻¹ * d⁻¹) * h⁻¹ := by group
  rw [commutatorElement_def]
  rw [e2, hdx]

theorem exists_E_witness {m : ℕ} (hm : 3 ≤ m) :
    ∃ x y : E (m + 2), ⁅x, y⁆ ∈ (psi (m := m)).ker ∧ ⁅x, y⁆ ≠ 1 := by
  set p₀ : Fin (m + 2) := ⟨0, by omega⟩
  set p₁ : Fin (m + 2) := ⟨1, by omega⟩
  set p₂ : Fin (m + 2) := ⟨2, by omega⟩
  set p₃ : Fin (m + 2) := ⟨3, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁]
  have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  have h03 : p₀ ≠ p₃ := by simp [p₀, p₃, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  have h13 : p₁ ≠ p₃ := by simp [p₁, p₃, Fin.ext_iff]
  have h23 : p₂ ≠ p₃ := by simp [p₂, p₃, Fin.ext_iff]
  set x : H (m + 2) := ⟨dd h01 h23, subset_closure ⟨_, _, _, _, _, _, rfl⟩⟩
  set y : H (m + 2) := ⟨dd h02 h13, subset_closure ⟨_, _, _, _, _, _, rfl⟩⟩
  have hxy : ((⁅x, y⁆ : H (m + 2)) : monomial (m + 2)) = negOne :=
    commutator_dd h01 h02 h03 h12 h13 h23
  -- lift `x`, `y` into `E`
  have lift : ∀ z : H (m + 2), ∃ z' : E (m + 2), ∃ c ∈ center (H (m + 2)),
      z = ((z' : H (m + 2))) * c := by
    intro z
    have hz : permH z ∈ alternatingGroup (Fin (m + 2)) := by
      rw [← range_permH]; exact ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := psi_surjective hm ⟨permH z, hz⟩
    have hz'' : permH (z' : H (m + 2)) = permH z := congrArg Subtype.val hz'
    refine ⟨z', (z' : H (m + 2))⁻¹ * z, ker_permH_le_center ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hz'', inv_mul_cancel]
  obtain ⟨x', cx, hcx, hx⟩ := lift x
  obtain ⟨y', cy, hcy, hy⟩ := lift y
  have hw : (((⁅x', y'⁆ : E (m + 2)) : H (m + 2)) : monomial (m + 2)) = negOne := by
    rw [← hxy, hx, hy, commutator_mul_central hcx hcy]
    rfl
  refine ⟨x', y', ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change perm (((⁅x', y'⁆ : E (m + 2)) : H (m + 2)) : monomial (m + 2)) = 1
    rw [hw, perm_negOne]
  · intro h1
    rw [h1] at hw
    exact negOne_ne_one (by rw [← hw]; rfl)

theorem finite_E {m : ℕ} (hm : 3 ≤ m) : Finite (E (m + 2)) := by
  haveI : Group.IsPerfect (E (m + 2)) := E_isPerfect hm
  have hc : (center (E (m + 2))).FiniteIndex := by
    have : (psi (m := m)).ker.FiniteIndex := Subgroup.finiteIndex_ker _
    exact Subgroup.finiteIndex_of_le ker_psi_le_center
  have := CFSG.Certificates.finite_commutatorSet_of_finiteIndex_center (G := E (m + 2))
  have hc : Finite (commutator (E (m + 2))) := inferInstance
  have htop : commutator (E (m + 2)) = ⊤ := Group.IsPerfect.commutator_eq_top
  exact Finite.of_surjective (commutator (E (m + 2))).subtype fun x =>
    ⟨⟨x, htop ▸ mem_top x⟩, rfl⟩

theorem exists_central_commutator {n : ℕ} (hn : 8 ≤ n) {S₀ : Type} [Group S₀] [Finite S₀]
    (hS₀ : Group.IsPerfect S₀) (p₀ : S₀ →* alternatingGroup (Fin n))
    (hp₀ : Function.Surjective p₀) (hk₀ : p₀.ker ≤ center S₀) (hc : Nat.card p₀.ker = 2) :
    ∃ a b : S₀, ⁅a, b⁆ ∈ p₀.ker ∧ ⁅a, b⁆ ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 3 ≤ m := by omega
  haveI : Finite (E (m + 2)) := finite_E hm
  haveI : Group.IsPerfect (E (m + 2)) := E_isPerfect hm
  have hcard : Nat.card (hopfMultiplier (alternatingGroup (Fin (m + 2)))) = 2 :=
    card_hopfMultiplier_alternatingGroup hn
  haveI : Finite (hopfMultiplier (alternatingGroup (Fin (m + 2)))) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hψ := psi_surjective (m := m) hm
  have hkψ := ker_psi_le_center (m := m)
  have hle : Nat.card (psi (m := m)).ker ≤ 2 := by
    exact (Nat.card_le_card_of_surjective _
      (hopfMultiplierToKer_surjective psi hψ hkψ)).trans_eq hcard
  have hgt : 1 < Nat.card (psi (m := m)).ker :=
    (Subgroup.one_lt_card_iff_ne_bot _).mpr (ker_psi_ne_bot (by omega))
  have hkc : Nat.card (psi (m := m)).ker = 2 := by omega
  have hp2 : IsPGroup 2 (psi (m := m)).ker := IsPGroup.of_card (n := 1) (by simpa using hkc)
  obtain ⟨α, hα, hαp⟩ := exists_lift_of_odd_index hS₀ inferInstance p₀ hp₀ hk₀ psi hψ hkψ hp2 1
    odd_one (by rw [hcard, hc, mul_one])
  obtain ⟨x, y, hxy, hxy1⟩ := exists_E_witness hm
  obtain ⟨a, rfl⟩ := hα x
  obtain ⟨b, rfl⟩ := hα y
  refine ⟨a, b, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, ← hαp, MonoidHom.comp_apply, map_commutatorElement]
    exact hxy
  · intro h1
    apply hxy1
    rw [← map_commutatorElement, h1, map_one]

end NikolovSegal.Quasisimple.DStarAlt
