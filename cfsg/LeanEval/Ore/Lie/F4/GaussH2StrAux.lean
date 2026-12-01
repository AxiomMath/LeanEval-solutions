module

public import CFSG.Blueprint.ChevalleyStrings

/-!
# H2′ W1 helper: uniform bounds on `stringUp + stringDown` and Cartan entries per tag.
-/

public section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem string_sum_le_of_check {τ : Tag} (B : ℕ)
    (hB : ∀ k < τ.rootCertificate.roots.length, ∀ i : Fin τ.rank,
      τ.rootCertificate.root k = Pi.single i 1 ∨ τ.rootCertificate.root k = -Pi.single i 1 ∨
        τ.stringData.up k i + τ.stringData.down k i ≤ B)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (i : Fin τ.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp τ i α + stringDown τ i α ≤ B := by
  obtain ⟨k, hk, rfl⟩ := RootCertificate.exists_root_eq τ.rootCertificate_check hα
  rcases hB k hk i with h | h | h
  · exact absurd h hne
  · exact absurd h hne'
  obtain ⟨-, h1⟩ := StringData.isRoot_root_add_iff τ.rootCertificate_check τ.stringData_check hk i
    hne hne'
  obtain ⟨-, h2⟩ := isRoot_add_smul_single_iff hα i hne hne'
  have key : ∀ m : ℤ, (-(τ.stringData.down k i : ℤ) ≤ m ∧ m ≤ τ.stringData.up k i) ↔
      (-(stringDown τ i (τ.rootCertificate.root k) : ℤ) ≤ m ∧
        m ≤ stringUp τ i (τ.rootCertificate.root k)) := fun m => (h1 m).symm.trans (h2 m)
  have a1 := (key (τ.stringData.up k i : ℤ)).1 ⟨by omega, le_rfl⟩
  have a2 := (key (stringUp τ i (τ.rootCertificate.root k) : ℤ)).2 ⟨by omega, le_rfl⟩
  have b1 := (key (-(τ.stringData.down k i : ℤ))).1 ⟨le_rfl, by omega⟩
  have b2 := (key (-(stringDown τ i (τ.rootCertificate.root k) : ℤ))).2 ⟨le_rfl, by omega⟩
  omega

theorem sum_le_D4 {α : Fin Tag.D4.rank → ℤ} (hα : IsRoot .D4 α) (i : Fin Tag.D4.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .D4 i α + stringDown .D4 i α ≤ 1 :=
  string_sum_le_of_check 1 (by decide +kernel) hα i hne hne'

theorem sum_le_E6 {α : Fin Tag.E6.rank → ℤ} (hα : IsRoot .E6 α) (i : Fin Tag.E6.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .E6 i α + stringDown .E6 i α ≤ 1 :=
  string_sum_le_of_check 1 (by decide +kernel) hα i hne hne'

theorem sum_le_E7 {α : Fin Tag.E7.rank → ℤ} (hα : IsRoot .E7 α) (i : Fin Tag.E7.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .E7 i α + stringDown .E7 i α ≤ 1 :=
  string_sum_le_of_check 1 (by decide +kernel) hα i hne hne'

theorem sum_le_E8 {α : Fin Tag.E8.rank → ℤ} (hα : IsRoot .E8 α) (i : Fin Tag.E8.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .E8 i α + stringDown .E8 i α ≤ 1 :=
  string_sum_le_of_check 1 (by decide +kernel) hα i hne hne'

theorem sum_le_F4 {α : Fin Tag.F4.rank → ℤ} (hα : IsRoot .F4 α) (i : Fin Tag.F4.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .F4 i α + stringDown .F4 i α ≤ 2 :=
  string_sum_le_of_check 2 (by decide +kernel) hα i hne hne'

theorem sum_le_G2 {α : Fin Tag.G2.rank → ℤ} (hα : IsRoot .G2 α) (i : Fin Tag.G2.rank)
    (hne : α ≠ Pi.single i 1) (hne' : α ≠ -Pi.single i 1) :
    stringUp .G2 i α + stringDown .G2 i α ≤ 3 :=
  string_sum_le_of_check 3 (by decide +kernel) hα i hne hne'

theorem cartan_natAbs_le_simplyLaced {τ : Tag}
    (hτ : τ = Tag.D4 ∨ τ = Tag.E6 ∨ τ = Tag.E7 ∨ τ = Tag.E8) (i j : Fin τ.rank) (h : i ≠ j) :
    (τ.cartan i j).natAbs ≤ 1 := by
  rcases hτ with rfl | rfl | rfl | rfl <;> revert i j <;> decide +kernel

theorem cartan_natAbs_le_F4 (i j : Fin Tag.F4.rank) (h : i ≠ j) : (Tag.F4.cartan i j).natAbs ≤ 2 := by
  revert i j; decide +kernel

theorem cartan_natAbs_le_G2 (i j : Fin Tag.G2.rank) (h : i ≠ j) : (Tag.G2.cartan i j).natAbs ≤ 3 := by
  revert i j; decide +kernel

end CFSG.LeanEval.Ore.Chev
