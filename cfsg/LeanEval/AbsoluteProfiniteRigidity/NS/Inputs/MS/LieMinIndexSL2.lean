module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSL2
public import CFSG.ClassicalInvolution.SL2Facts

/-!
# Proper subgroups of `SL₂(q)` and `PSL₂(q)` have index `≥ q / 2`

For a finite field `F` with `q = |F| ≥ 11`: every proper subgroup of `PSL₂(F)` has index at least
`q / 2` (Dickson for `q ≥ 16`, a permutation-representation count for `11 ≤ q ≤ 15`), and the same
holds for `SL₂(F)` (a subgroup `P` with `P Z = SL₂` is all of `SL₂` by perfectness).
-/

@[expose] public section

namespace NikolovSegal.MS.PSL2

/-- A proper subgroup of finite simple group `G` of index `n` gives `|G| ≤ n!`. -/
theorem card_le_factorial_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card G ≤ H.index.factorial := by
  classical
  have := Fintype.ofFinite G
  have hker : (MulAction.toPermHom G (G ⧸ H)).ker = ⊥ := by
    rcases (MonoidHom.normal_ker (MulAction.toPermHom G (G ⧸ H))).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hH
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ (MulAction.toPermHom G (G ⧸ H)).ker := by rw [h]; trivial
      rw [MonoidHom.mem_ker] at hg
      have := congrArg (fun π => π (QuotientGroup.mk (1 : G) : G ⧸ H)) hg
      simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one] at this
      have h2 : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 := by
        simpa [MulAction.Quotient.smul_mk] using this
      rw [QuotientGroup.eq] at h2
      simpa using h2
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).1 hker
  calc Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ H)) := Nat.card_le_card_of_injective _ hinj
    _ = H.index.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Subgroup.index, Nat.card_eq_fintype_card]

variable {F : Type} [Field F] [Finite F]

/-- Every proper subgroup of `PSL₂(F)`, `|F| ≥ 11`, has index at least `|F| / 2`. -/
theorem le_index_half (hF : 11 ≤ Nat.card F)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) (hH : H ≠ ⊤) :
    Nat.card F / 2 ≤ H.index := by
  have h2 := card_psl2_ge F
  have h3 : Nat.card H * H.index = Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Subgroup.card_mul_index H
  obtain ⟨hs, -⟩ := isSimple_not_commutative (F := F) (by omega)
  have h4 := card_le_factorial_index H hH
  set q := Nat.card F with hq
  set n := H.index with hn
  by_contra hlt
  rw [not_le] at hlt
  by_cases h16 : 16 ≤ q
  · have h1 := card_le_sq h16 H hH
    have h5 : q ^ 2 - 1 + 1 = q ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    have h6 : q * (q ^ 2 - 1) ≤ 2 * (q ^ 2 * n) := by
      calc q * (q ^ 2 - 1) ≤ 2 * Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := h2
        _ = 2 * (Nat.card H * n) := by rw [h3]
        _ ≤ 2 * (q ^ 2 * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    have h7 : q ^ 2 - 1 ≤ 2 * (q * n) := by
      have : q * (q ^ 2 - 1) ≤ q * (2 * (q * n)) := by
        calc _ ≤ _ := h6
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have h8 : 2 * n + 2 ≤ q := by omega
    nlinarith
  · have hn' : n.factorial ≥ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := h4
    have hfac : ∀ m, m ≤ n → m.factorial ≤ n.factorial := fun m hm => Nat.factorial_le hm
    have hq' : q ≤ 15 := by omega
    have hsq : q * (q ^ 2 - 1) ≤ 2 * n.factorial := h2.trans (by omega)
    interval_cases q <;> (
      first
      | (have : n ≤ 4 := by omega
         have := Nat.factorial_le this
         norm_num [Nat.factorial] at *; omega)
      | (have : n ≤ 5 := by omega
         have := Nat.factorial_le this
         norm_num [Nat.factorial] at *; omega)
      | (have : n ≤ 6 := by omega
         have := Nat.factorial_le this
         norm_num [Nat.factorial] at *; omega))

open Matrix in
open scoped commutatorElement in
/-- Every proper subgroup of `SL₂(F)`, `|F| ≥ 11`, has index at least `|F| / 2`. -/
theorem sl2_le_index_half (hF : 11 ≤ Nat.card F) (P : Subgroup (SpecialLinearGroup (Fin 2) F))
    (hP : P ≠ ⊤) : Nat.card F / 2 ≤ P.index := by
  classical
  set π : SpecialLinearGroup (Fin 2) F →* ProjectiveSpecialLinearGroup (Fin 2) F :=
    QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)) with hπ
  have hper := CFSG.ClassicalInvolution.sl2_isPerfect (F := F) (by omega)
  have hQ : P.map π ≠ ⊤ := by
    intro hQ
    apply hP
    have hsup : ∀ g : SpecialLinearGroup (Fin 2) F, ∃ p ∈ P,
        ∃ z ∈ Subgroup.center (SpecialLinearGroup (Fin 2) F), g = p * z := by
      intro g
      have : π g ∈ P.map π := by rw [hQ]; trivial
      obtain ⟨p, hp, hpg⟩ := this
      refine ⟨p, hp, p⁻¹ * g, ?_, by group⟩
      have : π (p⁻¹ * g) = 1 := by rw [map_mul, map_inv, hpg, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).1 this
    have hcomm : commutator (SpecialLinearGroup (Fin 2) F) ≤ P := by
      rw [commutator_def, Subgroup.commutator_le]
      intro g1 _ g2 _
      obtain ⟨p1, hp1, z1, hz1, rfl⟩ := hsup g1
      obtain ⟨p2, hp2, z2, hz2, rfl⟩ := hsup g2
      have e1 : z1 * (p2 * z2) * z1⁻¹ = p2 * z2 := by
        rw [(Subgroup.mem_center_iff.1 hz1 (p2 * z2)).symm]; group
      have e2 : z2 * p1⁻¹ * z2⁻¹ = p1⁻¹ := by
        rw [(Subgroup.mem_center_iff.1 hz2 p1⁻¹).symm]; group
      have : ⁅p1 * z1, p2 * z2⁆ = p1 * p2 * p1⁻¹ * p2⁻¹ := by
        rw [commutatorElement_def]
        calc p1 * z1 * (p2 * z2) * (p1 * z1)⁻¹ * (p2 * z2)⁻¹
            = p1 * (z1 * (p2 * z2) * z1⁻¹) * p1⁻¹ * (p2 * z2)⁻¹ := by group
          _ = p1 * p2 * (z2 * p1⁻¹ * z2⁻¹) * p2⁻¹ := by rw [e1]; group
          _ = _ := by rw [e2]
      rw [this]
      exact mul_mem (mul_mem (mul_mem hp1 hp2) (inv_mem hp1)) (inv_mem hp2)
    rw [eq_top_iff, ← hper.commutator_eq_top]
    exact hcomm
  have h1 := le_index_half hF _ hQ
  have h2 : (Subgroup.comap π (P.map π)).index = (P.map π).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
  have h3 : (Subgroup.comap π (P.map π)).index ∣ P.index :=
    Subgroup.index_dvd_of_le (Subgroup.le_comap_map _ _)
  have h4 : P.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  exact h1.trans (h2 ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3)

open Matrix in
/-- A non-trivial subgroup (the image of an embedded `SL₂(F)`) all of whose proper subgroups
have index `≥ |F| / 2`. -/
theorem exists_sub_of_injective_sl2 {G : Type*} [Group G] (hF : 11 ≤ Nat.card F)
    (f : SpecialLinearGroup (Fin 2) F →* G) (hf : Function.Injective f) :
    ∃ Y : Subgroup G, Y ≠ ⊥ ∧ ∀ H : Subgroup Y, H ≠ ⊤ → Nat.card F / 2 ≤ H.index := by
  refine ⟨f.range, ?_, fun H hH => ?_⟩
  · intro hY
    let x : SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hx : x ≠ 1 := by
      intro h
      have := congrArg (fun y : SpecialLinearGroup (Fin 2) F => (y : Matrix (Fin 2) (Fin 2) F) 0 1) h
      simp [x] at this
    apply hx
    apply hf
    have : f x ∈ f.range := ⟨x, rfl⟩
    rw [hY, Subgroup.mem_bot] at this
    rw [this, map_one]
  · have hs : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
    have hP : H.comap f.rangeRestrict ≠ ⊤ := by
      intro h
      apply hH
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hs y
      have : x ∈ H.comap f.rangeRestrict := by rw [h]; trivial
      exact this
    have := sl2_le_index_half hF _ hP
    rwa [Subgroup.index_comap_of_surjective _ hs] at this

end NikolovSegal.MS.PSL2
