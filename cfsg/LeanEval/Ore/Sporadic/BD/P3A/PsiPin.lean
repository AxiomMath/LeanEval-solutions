module

public import CFSG.Monster.B.Fischer.Fi22Model

/-!
# P3A: pinning `Ψ` on generators (glue shell)

* `eq_of_conj_gens`: an element of `fi22R` is determined by its conjugation action on a generating
  set of `fi22P`.
* `perfect_le_of_index_two`, `eq_of_perfect_card`: a perfect subgroup of `Q` of the order of the
  normal subgroup `N` of index 2 with `N` perfect equals `N`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.Monster.B.Fischer

theorem eq_of_conj_gens {a b : Equiv.Perm (Fin 3510)}
    (hgen : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3510))) = fi22P) (X Y : ↥fi22R)
    (ha : (X : Equiv.Perm (Fin 3510)) * a * (X : Equiv.Perm (Fin 3510))⁻¹ =
      (Y : Equiv.Perm (Fin 3510)) * a * (Y : Equiv.Perm (Fin 3510))⁻¹)
    (hb : (X : Equiv.Perm (Fin 3510)) * b * (X : Equiv.Perm (Fin 3510))⁻¹ =
      (Y : Equiv.Perm (Fin 3510)) * b * (Y : Equiv.Perm (Fin 3510))⁻¹) : X = Y := by
  obtain ⟨x, hx⟩ := X
  obtain ⟨y, hy⟩ := Y
  simp only at ha hb
  have hc : ∀ g : Equiv.Perm (Fin 3510), x * g * x⁻¹ = y * g * y⁻¹ → (x⁻¹ * y) * g = g * (x⁻¹ * y) := by
    intro g h
    calc x⁻¹ * y * g = x⁻¹ * (y * g * y⁻¹) * y := by group
      _ = x⁻¹ * (x * g * x⁻¹) * y := by rw [h]
      _ = g * (x⁻¹ * y) := by group
  have hcent : fi22P ≤ Subgroup.centralizer ({x⁻¹ * y} : Set (Equiv.Perm (Fin 3510))) := by
    rw [← hgen, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.mem_centralizer_singleton_iff.2 (hc _ ha).symm
    · exact Subgroup.mem_centralizer_singleton_iff.2 (hc _ hb).symm
  have hZR : x⁻¹ * y ∈ fi22R := fi22R.mul_mem (fi22R.inv_mem hx) hy
  have h1 : fi22ConjHom (⟨x⁻¹ * y, hZR⟩ : fi22R) = fi22ConjHom 1 := by
    refine MulEquiv.ext fun g => Subtype.ext ?_
    rw [fi22ConjHom_apply]
    have := Subgroup.mem_centralizer_singleton_iff.1 (hcent g.2)
    simp only [map_one, MulAut.one_apply]
    show (x⁻¹ * y) * (g : Equiv.Perm (Fin 3510)) * (x⁻¹ * y)⁻¹ = g
    rw [← this]; group
  have h2 := fi22ConjHom_injective h1
  have h3 : x⁻¹ * y = 1 := congrArg Subtype.val h2
  have : x = y := by
    have := congrArg (x * ·) h3
    simpa using this.symm
  exact Subtype.ext this

/-- A perfect subgroup of `Q` of the order of the index-2 normal subgroup `N` equals `N`. -/
theorem eq_of_perfect_of_card {Q : Type*} [Group Q] [Finite Q] (N F : Subgroup Q) [N.Normal]
    (hindex : Nat.card Q = 2 * Nat.card N) (hF : ⁅F, F⁆ = F) (hcard : Nat.card F = Nat.card N) :
    F = N := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : Nat.card (Q ⧸ N) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hpos : 0 < Nat.card N := Nat.card_pos
    rw [hindex] at h
    nlinarith
  haveI : Fact (Nat.Prime (Nat.card (Q ⧸ N))) := ⟨by rw [hq]; exact Nat.prime_two⟩
  haveI : IsCyclic (Q ⧸ N) := isCyclic_of_prime_card rfl
  letI : CommGroup (Q ⧸ N) := IsCyclic.commGroup
  have hle : F ≤ N := by
    have h1 : (F.map (QuotientGroup.mk' N)) = ⊥ := by
      have h2 : ⁅F.map (QuotientGroup.mk' N), F.map (QuotientGroup.mk' N)⁆ =
          F.map (QuotientGroup.mk' N) := by
        rw [← Subgroup.map_commutator, hF]
      have h3 : ⁅F.map (QuotientGroup.mk' N), F.map (QuotientGroup.mk' N)⁆ ≤ ⊥ := by
        rw [Subgroup.commutator_le]
        intro g₁ _ g₂ _
        rw [Subgroup.mem_bot, commutatorElement_def]
        simp [mul_comm]
      rw [← h2]
      exact le_bot_iff.1 h3
    intro x hx
    have : (QuotientGroup.mk' N) x ∈ F.map (QuotientGroup.mk' N) := Subgroup.mem_map_of_mem _ hx
    rw [h1] at this
    simpa using this
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.ge)

end CFSG.LeanEval.Ore.P3A
