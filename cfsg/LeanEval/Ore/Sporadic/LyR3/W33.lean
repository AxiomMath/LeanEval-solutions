module

public import LeanEval.Ore.Sporadic.LyR3.LyonsData
public import LeanEval.Ore.Sporadic.LyR3.W33Asm
public import LeanEval.Ore.Sporadic.LyR3.W33U
public import LeanEval.Ore.Sporadic.McL.Export

/-!
# Ly: the elements of order 33 are commutators

`w33`: every element `g` of `J` of order 33 with `g ^ 11` conjugate to `x1J` (class 3A) is a commutator;
`w33_of_class3`: the same for all elements of order 33, given that every element of order 3 is conjugate to
`x1J` or `x1J * x2J` (the classification of the elements of order 3).
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

namespace CFSG.LeanEval.Ore.LyR3

attribute [local instance] commutatorElement

open Subgroup CFSG.Sporadic.Recognition.LyonsSims CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
  CFSG.Blueprint.NativeSporadic

theorem card_McL_native : Nat.card (Carrier .McL) = 898128000 := by
  have e : Carrier .McL ≃* McLS.Gp := CFSG.Sporadic.McL.mclEquivJ.trans McLS.JequivGp
  rw [Nat.card_congr e.toEquiv]
  exact McLS.card_Gp

theorem orderOf_conj_eq {G : Type*} [Group G] {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq a).symm

/-- elements of order 11 in a group with the McL class export have centraliser of order 11 -/
theorem cent11_of_export {Q : Type*} [Group Q] (hE : McLS.ClassExport Q) {x : Q}
    (hx : orderOf x = 11) : Nat.card ↥(centralizer ({x} : Set Q)) = 11 := by
  obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := hE
  rcases h5 x with h | ⟨k, hk⟩
  · rw [h, orderOf_one] at hx; omega
  · have hok : McLS.mclOrd k = 11 := by rw [← h2 k, orderOf_conj_eq hk]; exact hx
    have hc : ∀ k : Fin 23, McLS.mclOrd k = 11 → McLS.mclCent k = 11 := by decide
    rw [← card_centralizer_eq_of_isConj hk, h3 k]
    exact hc k hok

theorem cent11_of_equiv {Q : Type*} [Group Q] (e : Q ≃* CFSG.Blueprint.NativeSporadic.McL) {x : Q}
    (hx : orderOf x = 11) : Nat.card ↥(centralizer ({x} : Set Q)) = 11 := by
  have hE : McLS.ClassExport CFSG.Blueprint.NativeSporadic.McL := McLS.McL_classExport
  have h := McLS.ClassExport.of_equiv (G := CFSG.Blueprint.NativeSporadic.McL) (H := Q) e.symm hE
  exact cent11_of_export h hx

theorem card_C_x1 : Nat.card ↥(centralizer ({x1J} : Set J)) = 2694384000 := by
  obtain ⟨hz, -, ⟨e⟩, -⟩ := lyons_spec
  have h1 : Nat.card (CentQuot x1J) = 898128000 := by
    rw [Nat.card_congr e.toEquiv]; exact card_McL_native
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (zpowers (⟨x1J, self_mem_centralizer_singleton x1J⟩ : ↥(centralizer ({x1J} : Set J))))
  have h3 : Nat.card (zpowers (⟨x1J, self_mem_centralizer_singleton x1J⟩ :
      ↥(centralizer ({x1J} : Set J)))) = 3 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hz]
  rw [h2, h3]
  change Nat.card (CentQuot x1J) * 3 = _
  rw [h1]

theorem card_cent_le_of_quot {M : Type*} [Group M] [Finite M] (Z : Subgroup M) [Z.Normal]
    (σ : M) (hC : Nat.card ↥(centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z))) = 11)
    (hM : Nat.card M = 2694384000) (hQ : Nat.card (M ⧸ Z) = 898128000) :
    Nat.card ↥(centralizer ({σ} : Set M)) ≤ 33 := by
  have hle : centralizer ({σ} : Set M) ≤
      (centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z))).comap (QuotientGroup.mk' Z) := by
    intro u hu
    have hu' := mem_centralizer_singleton_iff.1 hu
    have h2 := congrArg (QuotientGroup.mk' Z) hu'
    rw [map_mul, map_mul] at h2
    exact mem_centralizer_singleton_iff.2 h2
  have hidx := Subgroup.index_comap_of_surjective (centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z)))
    (QuotientGroup.mk'_surjective Z)
  have ha := Subgroup.card_mul_index
    ((centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z))).comap (QuotientGroup.mk' Z))
  have hb := Subgroup.card_mul_index (centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z)))
  rw [hC, hQ] at hb
  rw [hidx, hM] at ha
  have hi : (centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z))).index = 81648000 := by omega
  rw [hi] at ha
  have h33 : Nat.card ↥((centralizer ({(σ : M ⧸ Z)} : Set (M ⧸ Z))).comap (QuotientGroup.mk' Z)) = 33 := by
    omega
  rw [← h33]
  exact Subgroup.card_le_of_le hle

theorem hcent_x1 : ∀ σ : ↥(centralizer ({x1J} : Set J)), orderOf σ = 11 →
    Nat.card ↥(centralizer ({σ} : Set ↥(centralizer ({x1J} : Set J)))) ≤ 33 := by
  intro σ hσ
  obtain ⟨hz, -, ⟨e⟩, -⟩ := lyons_spec
  have hzc3 : orderOf (⟨x1J, self_mem_centralizer_singleton x1J⟩ :
      ↥(centralizer ({x1J} : Set J))) = 3 := by rw [Subgroup.orderOf_mk]; exact hz
  have hπo : orderOf (σ : CentQuot x1J) = 11 := by
    have hd : orderOf (σ : CentQuot x1J) ∣ 11 := by
      rw [← hσ]; exact orderOf_map_dvd (QuotientGroup.mk' _) σ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).1 hd with h | h
    · exfalso
      have hmem := (QuotientGroup.eq_one_iff σ).1 (orderOf_eq_one_iff.1 h)
      have hdv := orderOf_dvd_of_mem_zpowers hmem
      rw [hσ, hzc3] at hdv
      omega
    · exact h
  have hcq : Nat.card (CentQuot x1J) = 898128000 := by
    rw [Nat.card_congr e.toEquiv]; exact card_McL_native
  exact card_cent_le_of_quot _ σ (cent11_of_equiv e hπo) card_C_x1 hcq

theorem w33_of_pow {g : J} (hg : orderOf g = 33) (h : g ^ 11 = x1J) : g ∈ commutatorSet J := by
  obtain ⟨s, hs⟩ := x1J_real
  exact W33.w33_gen lyons_spec.1 hs card_C_x1 hcent_x1 hg h

theorem mem_commutatorSet_conj {G : Type*} [Group G] {g c : G} (h : c * g * c⁻¹ ∈ commutatorSet G) :
    g ∈ commutatorSet G := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨c⁻¹ * a * c, c⁻¹ * b * c, ?_⟩
  have key : ⁅c⁻¹ * a * c, c⁻¹ * b * c⁆ = c⁻¹ * ⁅a, b⁆ * c := by
    simp only [commutatorElement_def]; group
  rw [key, hab]; group

/-- every element of order 33 whose 11th power is in the class of `x1J` is a commutator -/
theorem w33_conj {g : J} (hg : orderOf g = 33) (h : IsConj (g ^ 11) x1J) : g ∈ commutatorSet J := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine mem_commutatorSet_conj (c := c) (w33_of_pow ?_ ?_ |> fun h => h)
  · rw [← (MulAut.conj c).orderOf_eq g] at hg
    simpa [MulAut.conj_apply] using hg
  · rw [conj_pow]; exact hc


theorem orderOf_pow_33 {g : J} (hg : orderOf g = 33) : orderOf (g ^ 11) = 3 ∧ orderOf (g ^ 3) = 11 := by
  constructor
  · rw [orderOf_pow' _ (by norm_num), hg]; norm_num
  · rw [orderOf_pow' _ (by norm_num), hg]; norm_num

/-- if every element of order 3 commuting with an element of order 11 lies in the class of `x1J`,
all elements of order 33 are commutators -/
theorem w33_of_3A (h3A : ∀ u : J, orderOf u = 3 → (∃ σ : J, orderOf σ = 11 ∧ σ * u = u * σ) →
    IsConj u x1J) : ∀ g : J, orderOf g = 33 → g ∈ commutatorSet J := by
  intro g hg
  obtain ⟨h1, h2⟩ := orderOf_pow_33 hg
  exact w33_conj hg (h3A (g ^ 11) h1 ⟨g ^ 3, h2, by rw [← pow_add, ← pow_add, add_comm]⟩)

/-- given the classification of the elements of order 3 (each is conjugate to `x1J` or `x1J * x2J`),
every element of order 33 is a commutator -/
theorem w33_of_class3 (hcl : ∀ u : J, orderOf u = 3 → IsConj x1J u ∨ IsConj (x1J * x2J) u) :
    ∀ g : J, orderOf g = 33 → g ∈ commutatorSet J := by
  apply w33_of_3A
  intro u hu ⟨σ, hσ, hσu⟩
  rcases hcl u hu with h | h
  · exact h.symm
  · exfalso
    have hmem : σ ∈ centralizer ({u} : Set J) := mem_centralizer_singleton_iff.2 hσu
    have hd := Subgroup.orderOf_dvd_natCard _ hmem
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_coe, hσ, ← card_centralizer_eq_of_isConj h] at hd
    rcases lyons_spec.2.2.2 with h' | h' <;> rw [h'] at hd <;> omega


theorem card_J_w33 : Nat.card J = 51765179004000000 := by
  rw [← Nat.card_congr (lyEquivJ : CFSG.Blueprint.NativeSporadic.Ly ≃* J).toEquiv]
  exact CFSG.Sporadic.Ly.card_Ly

/-- an element of order 3 commuting with an element of order 11 is in the class of `x1J` -/
theorem three_A_of_commute_eleven {u σ : J} (hu : orderOf u = 3) (hσ : orderOf σ = 11)
    (h : σ * u = u * σ) : IsConj u x1J := by
  obtain ⟨s, hs⟩ := x1J_real
  exact W33.three_conj_gen lyons_spec.1 hs card_C_x1 hcent_x1
    (by rw [card_J_w33]; norm_num) (by rw [card_J_w33]; norm_num) hu hσ h

/-- **w33**: every element of order 33 of `J` is a commutator -/
theorem w33 : ∀ g : J, orderOf g = 33 → g ∈ commutatorSet J :=
  w33_of_3A (fun _ hu ⟨_, hσ, h⟩ => three_A_of_commute_eleven hu hσ h)

end CFSG.LeanEval.Ore.LyR3
