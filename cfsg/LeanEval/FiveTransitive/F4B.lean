module

public import LeanEval.FiveTransitive.F4A

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement

namespace F4C

/-- The index of the simple root `α₄`. -/
@[expose] def i4 : Fin Tag.F4.rank := ⟨3, by decide⟩

/-- Roots with positive `α₄`-coefficient: the radical of the `B3`-Levi parabolic. -/
@[expose] def S1 : Set (Fin Tag.F4.rank → ℤ) := {v | IsRoot .F4 v ∧ 1 ≤ v i4}

theorem root_pos_of_S1 : ∀ k : Fin 48, 1 ≤ (Tag.F4.rootCertificate.root k) i4 →
    0 < height (Tag.F4.rootCertificate.root k) := by decide +kernel

theorem S1_pos : ∀ α ∈ S1, IsRoot .F4 α ∧ 0 < height α := by
  rintro v ⟨hv, h3⟩
  refine ⟨hv, ?_⟩
  obtain ⟨k, rfl⟩ := isRoot_f4_iff.1 hv
  exact root_pos_of_S1 k h3

theorem S1_closed : ∀ α ∈ S1, ∀ β ∈ S1, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IsRoot .F4 (a • α + b • β) →
    a • α + b • β ∈ S1 := by
  rintro α ⟨-, hα⟩ β ⟨-, hβ⟩ a b ha hb h
  refine ⟨h, ?_⟩
  show 1 ≤ a • α i4 + b • β i4
  simp only [nsmul_eq_mul]
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  nlinarith

/-- The list of positions of `S1`. -/
@[expose] def S1pos : Finset ℕ := {24, 26, 29, 31, 36, 38, 41, 43, 32, 39, 42, 45, 46, 47, 44}

theorem S1_eq_image : S1 = rp '' (S1pos : Set ℕ) := by
  ext v
  constructor
  · rintro ⟨hv, h3⟩
    have hpos : 0 < height v := (S1_pos v ⟨hv, h3⟩).2
    obtain ⟨i, hi1, hi2, rfl⟩ := (f4_even_positive_root_commutator_table.{0}.1 v).1 ⟨hv, hpos⟩
    refine ⟨i, ?_, rfl⟩
    have : ∀ i : Fin 24, 1 ≤ (rp (i.val + 24)) i4 → (i.val + 24) ∈ S1pos := by decide +kernel
    have := this ⟨i - 24, by omega⟩ (by simpa [show i - 24 + 24 = i by omega, rp] using h3)
    simpa [show i - 24 + 24 = i by omega] using this
  · rintro ⟨i, hi, rfl⟩
    have hmem : ∀ i ∈ S1pos, (24 ≤ i ∧ i ≤ 47) ∧ 1 ≤ (rp i) i4 := by decide +kernel
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem i hi
    refine ⟨?_, h3⟩
    exact ((f4_even_positive_root_commutator_table.{0}.1 (rp i)).2 ⟨i, h1, h2, rfl⟩).1

theorem S1_ncard : S1.ncard = 15 := by
  rw [S1_eq_image, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · rfl
  · intro i hi j hj h
    have hmem : ∀ i ∈ S1pos, 24 ≤ i ∧ i ≤ 47 := by decide +kernel
    obtain ⟨hi1, hi2⟩ := hmem i hi
    obtain ⟨hj1, hj2⟩ := hmem j hj
    obtain ⟨-, hli⟩ := f4_height_orbitCertRoot_pos ⟨i, by omega⟩ hi1
    obtain ⟨-, hlj⟩ := f4_height_orbitCertRoot_pos ⟨j, by omega⟩ hj1
    exact RootOps.orbitCertRoot_injOn hli hlj h

theorem S1pos_cases : ∀ p ∈ S1pos, p = 44 ∨ ∃ i : Fin 14, pos1 i = p := by decide +kernel

theorem pos1_mem_S1pos : ∀ i : Fin 14, pos1 i ∈ S1pos := by decide +kernel

variable {F : Type} [Field F] [CharP F 2]

theorem E_map_eq : (f4D1 F).E.map (adjointGroup Tag.F4 F).subtype = rootSpan Tag.F4 F S1 := by
  rw [rootSpan_eq_closure]
  unfold HRc.E
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, hg | hg, rfl⟩
    · obtain ⟨d, rfl⟩ := hg
      refine ⟨rp 44, ?_, Multiplicative.toAdd d, rfl⟩
      rw [S1_eq_image]; exact ⟨44, by decide, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      refine ⟨rp (pos1 i), ?_, Multiplicative.toAdd d, rfl⟩
      rw [S1_eq_image]; exact ⟨pos1 i, pos1_mem_S1pos i, rfl⟩
  · rintro ⟨α, hα, c, rfl⟩
    rw [S1_eq_image] at hα
    obtain ⟨p, hp, rfl⟩ := hα
    rcases S1pos_cases p hp with rfl | ⟨i, rfl⟩
    · exact ⟨(f4D1 F).Zc c, (f4D1 F).Zc_mem_gens c, rfl⟩
    · exact ⟨(f4D1 F).X i c, (f4D1 F).X_mem_gens i c, rfl⟩

theorem card_E1 [Fintype F] : Nat.card (f4D1 F).E = Fintype.card F ^ 15 := by
  have h1 : Nat.card ((f4D1 F).E.map (adjointGroup Tag.F4 F).subtype) = Nat.card (f4D1 F).E :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
  rw [E_map_eq] at h1
  rw [← h1, card_rootSpan S1_pos S1_closed, S1_ncard, Nat.card_eq_fintype_card]

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
