module

public import LeanEval.Ore.Sporadic.LyR3.Lyons
public import LeanEval.Ore.Sporadic.LyR3.W33Real
public import LeanEval.Ore.Sporadic.LyR3.W33Lift
public import Certificates.Certificate6109
public import CFSG.Sporadic.Recognition.LyonsAS4Quot
public import CFSG.Sporadic.Recognition.LyonsLocalPerfect
public import CFSG.Sporadic.Recognition.LyonsLocalCentralizerE
public import CFSG.GH74.GLS.Stage2.Bender.Thm1.P67LyCoreThreeBFinal

/-!
# Ly: the standard 3-elements `x₁` (3A) and `x₁ x₂` (3B) of the Lyons–Sims data of `J`

* `C(x₁)/⟨x₁⟩ ≃* McL`, `center C(x₁) = ⟨x₁⟩`, `orderOf x₁ = 3`;
* `|C(x₁ x₂)| ∈ {87480, 174960}`.
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.Recognition.LyonsSims
open CFSG.GH74.GLS.Stage2.Bender.Thm1.LyCore

theorem exists_lyData_J : ∃ (t : J) (ρ : ↥(Subgroup.centralizer ({t} : Set J)) →* Equiv.Perm (Fin 11)),
    LyData J t ρ :=
  exists_lyData_of_oneClassDoubleCover oneClassDoubleCover_J

theorem QE_le_centralizer_mul {G : Type*} [Group G] (a b : G) :
    QE a b ≤ Subgroup.centralizer ({a * b} : Set G) := by
  intro g hg
  rw [mem_QE] at hg
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc g * (a * b) = (g * a) * b := by group
    _ = (a * g) * b := by rw [hg.1]
    _ = a * (g * b) := by group
    _ = a * (b * g) := by rw [hg.2]
    _ = a * b * g := by group

/-- the standard data of `J`: `x₁` (class 3A), `x₁ x₂` (class 3B) -/
theorem lyons_std : ∃ x1 x2 : J, orderOf x1 = 3 ∧
    Subgroup.center ↥(Subgroup.centralizer ({x1} : Set J)) =
      Subgroup.zpowers (⟨x1, self_mem_centralizer_singleton x1⟩ :
        ↥(Subgroup.centralizer ({x1} : Set J))) ∧
    Nonempty (CentQuot x1 ≃* CFSG.Blueprint.NativeSporadic.McL) ∧
    (Nat.card ↥(Subgroup.centralizer ({x1 * x2} : Set J)) = 87480 ∨
      Nat.card ↥(Subgroup.centralizer ({x1 * x2} : Set J)) = 174960) ∧
    (∃ s : J, s * x1 * s⁻¹ = x1⁻¹) ∧
    (∀ g : J, orderOf g = 3 → IsConj g x1 ∨ IsConj g (x1 * x2)) ∧
    orderOf (x1 * x2) = 3 ∧
    (∀ u : CentQuot x1, orderOf u = 3 → ∃ w : ↥(Subgroup.centralizer ({x1} : Set J)),
      orderOf w = 3 ∧ IsConj (QuotientGroup.mk w : CentQuot x1) u) ∧
    (∃ s : J, s * (x1 * x2) * s⁻¹ = (x1 * x2)⁻¹) ∧
    Group.IsPerfect ↥(Subgroup.centralizer ({x1} : Set J)) := by
  obtain ⟨t, ρ, D⟩ := exists_lyData_J
  obtain ⟨x1, x2, x3, S⟩ := D.exists_lyStd
  have hord : orderOf ((x1 : J) * (x2 : J)) = 3 := orderOf_x1x2 D S
  refine ⟨(x1 : J), (x2 : J), LyData.orderOf_x₁ S, D.center_centralizer S,
    D.centQuot_mcl S.pow₁ S.rho₁, ?_, exists_inverter D S,
    (D.lemma45_classes Certificates.certificate6109 S).1, hord,
    fun u hu => exists_order3_lift Certificates.certificate6109 D S u hu,
    exists_inverter_y12 D S, D.isPerfect_centralizer S⟩
  have hle : Nat.card ↥(Subgroup.centralizer ({(x1 : J) * (x2 : J)} : Set J)) ≤ 174960 :=
    lyThreeBOrder_thm J (Nonempty.intro (by exact lyEquivJ.symm)) t ρ D x1 x2 x3 S
  have hdvd : 87480 ∣ Nat.card ↥(Subgroup.centralizer ({(x1 : J) * (x2 : J)} : Set J)) := by
    rw [← D.card_QE S]
    exact Subgroup.card_dvd_of_le (QE_le_centralizer_mul _ _)
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({(x1 : J) * (x2 : J)} : Set J)) := Nat.card_pos
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · omega
    · left; omega
    · right; omega
  · omega

/-- the standard 3A element `x₁` -/
noncomputable def x1J : J := Classical.choose lyons_std

/-- the second standard 3-element `x₂` (`x₁ x₂` is in class 3B) -/
noncomputable def x2J : J := Classical.choose (Classical.choose_spec lyons_std)

theorem lyons_spec : orderOf x1J = 3 ∧
    Subgroup.center ↥(Subgroup.centralizer ({x1J} : Set J)) =
      Subgroup.zpowers (⟨x1J, self_mem_centralizer_singleton x1J⟩ :
        ↥(Subgroup.centralizer ({x1J} : Set J))) ∧
    Nonempty (CentQuot x1J ≃* CFSG.Blueprint.NativeSporadic.McL) ∧
    (Nat.card ↥(Subgroup.centralizer ({x1J * x2J} : Set J)) = 87480 ∨
      Nat.card ↥(Subgroup.centralizer ({x1J * x2J} : Set J)) = 174960) := by
  have h := Classical.choose_spec (Classical.choose_spec lyons_std)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `x₁` is real: inverted by some element of `J` -/
theorem x1J_real : ∃ s : J, s * x1J * s⁻¹ = x1J⁻¹ :=
  (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.1

/-- **class 3**: every element of order 3 is conjugate to `x1J` (3A) or `x1J * x2J` (3B) -/
theorem class3_J : ∀ u : J, orderOf u = 3 → IsConj x1J u ∨ IsConj (x1J * x2J) u := fun u hu => by
  rcases (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.2.1 u hu with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem order_x1x2_J : orderOf (x1J * x2J) = 3 :=
  (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.2.2.1

/-- order-3 elements of `C(x₁)/⟨x₁⟩` lift to elements of order 3 of `C(x₁)` (up to conjugacy) -/
theorem lift_order3_J : ∀ u : CentQuot x1J, orderOf u = 3 →
    ∃ w : ↥(Subgroup.centralizer ({x1J} : Set J)), orderOf w = 3 ∧
      IsConj (QuotientGroup.mk w : CentQuot x1J) u :=
  (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.2.2.2.1

/-- `x₁ x₂` is real -/
theorem x1x2_real : ∃ s : J, s * (x1J * x2J) * s⁻¹ = (x1J * x2J)⁻¹ :=
  (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.2.2.2.2.1

/-- `C(x₁)` is perfect -/
theorem x1J_perfect : Group.IsPerfect ↥(Subgroup.centralizer ({x1J} : Set J)) :=
  (Classical.choose_spec (Classical.choose_spec lyons_std)).2.2.2.2.2.2.2.2.2

theorem not_seven_dvd_card_3B : ¬ 7 ∣ Nat.card ↥(Subgroup.centralizer ({x1J * x2J} : Set J)) := by
  rcases lyons_spec.2.2.2 with h | h <;> rw [h] <;> norm_num

end CFSG.LeanEval.Ore.LyR3
