module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.P1329
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data

/-!
# BigPair: a 3-element with small centraliser meet for order-29 elements
Input of `h13_29_Gmat` (`GmatAsm.lean`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)

open Subgroup

section Abstract

variable {M : Type*} [Group M] [Finite M]

theorem exists_sylow_zpowers_29 (hM : ¬ 29 ^ 2 ∣ Nat.card M) {z : M} (hz : orderOf z = 29) :
    ∃ P : Sylow 29 M, (P : Subgroup M) = zpowers z := by
  haveI h29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hyp : IsPGroup 29 (zpowers z) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
  obtain ⟨P, hP⟩ := hyp.exists_le_sylow
  refine ⟨P, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge hP
  obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
  have hdvd : Nat.card (P : Subgroup M) ∣ Nat.card M := Subgroup.card_subgroup_dvd_card _
  rw [hm] at hdvd ⊢
  rw [Nat.card_zpowers, hz]
  have : m ≤ 1 := by
    by_contra hc
    exact hM ((pow_dvd_pow 29 (show 2 ≤ m by omega)).trans hdvd)
  interval_cases m <;> norm_num

theorem card_cent_conj_le (g y : M) :
    Nat.card (centralizer ({g * y * g⁻¹} : Set M)) ≤ Nat.card (centralizer ({y} : Set M)) := by
  refine Nat.card_le_card_of_injective
    (fun w => (⟨g⁻¹ * w * g, ?_⟩ : centralizer ({y} : Set M))) ?_
  · have := w.2
    rw [mem_centralizer_singleton_iff] at this ⊢
    calc g⁻¹ * w * g * y = g⁻¹ * (w * (g * y * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * y * g⁻¹) * w) * g := by rw [this]
      _ = y * (g⁻¹ * w * g) := by group
  · intro a b h
    have := congrArg Subtype.val h
    simpa using this

theorem exists_u3_of_cover (hM : ¬ 29 ^ 2 ∣ Nat.card M) {ζ : M} (hζ : orderOf ζ = 3)
    {J : Type*} [Group J] [Finite J] (φ : centralizer ({ζ} : Set M) →* J)
    (hφ : Function.Surjective φ)
    (hker : ∀ k : centralizer ({ζ} : Set M), φ k = 1 → (k : M) ∈ zpowers ζ)
    (hJ : ∀ x : J, orderOf x = 29 → Nat.card (centralizer {x}) ≤ 29)
    (h29 : 29 ∣ Nat.card J) :
    ∀ y : M, orderOf y = 29 → ∃ u : M, orderOf u = 3 ∧ u * y = y * u ∧
      Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) ≤ 87 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  intro y hy
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := J) 29 h29
  obtain ⟨c, rfl⟩ := hφ x
  have hdvd : 29 ∣ orderOf c := hx ▸ orderOf_map_dvd φ c
  have hc0 : orderOf c ≠ 0 := orderOf_pos c |>.ne'
  set c' := c ^ (orderOf c / 29) with hc'
  have hc'ord : orderOf c' = 29 := orderOf_pow_orderOf_div hc0 hdvd
  have ha : orderOf (c' : M) = 29 := by rw [Subgroup.orderOf_coe]; exact hc'ord
  obtain ⟨Py, hPy⟩ := exists_sylow_zpowers_29 hM hy
  obtain ⟨Pa, hPa⟩ := exists_sylow_zpowers_29 hM ha
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M Pa Py
  have hyP : y ∈ (Py : Subgroup M) := hPy ▸ mem_zpowers y
  rw [← hg, Sylow.coe_subgroup_smul, hPa, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hyP
  set a' : M := g⁻¹ * y * g with ha'
  have ha'mem : a' ∈ zpowers (c' : M) := by
    have : (MulAut.conj g)⁻¹ • y = a' := by
      simp [MulAut.smul_def, ha', mul_assoc]
    rwa [this] at hyP
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp ha'mem
  have hyeq : y = g * a' * g⁻¹ := by simp [ha', mul_assoc]
  have ha'ord : orderOf a' = 29 := by
    have := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) y
    rw [hy] at this
    simpa [ha', mul_assoc] using this
  have hcomm : ζ * a' = a' * ζ := by
    rw [← hk]
    have h1 : ((c' : M)) * ζ = ζ * (c' : M) := by
      have := c'.2
      rw [mem_centralizer_singleton_iff] at this
      exact this
    exact ((Commute.zpow_right (show Commute ζ (c' : M) from h1.symm) k).eq)
  have hD := card_cent_le_of_cover (y := a') (u := ζ) ha'ord hζ hcomm φ hker hJ
  refine ⟨g * ζ * g⁻¹, ?_, ?_, ?_⟩
  · have := MulEquiv.orderOf_eq (MulAut.conj g) ζ
    rw [hζ] at this
    simpa [mul_assoc] using this
  · rw [hyeq]
    calc g * ζ * g⁻¹ * (g * a' * g⁻¹) = g * (ζ * a') * g⁻¹ := by group
      _ = g * (a' * ζ) * g⁻¹ := by rw [hcomm]
      _ = g * a' * g⁻¹ * (g * ζ * g⁻¹) := by group
  · refine le_trans (Nat.card_le_card_of_injective
      (fun w => (⟨g⁻¹ * w * g, ?_⟩ : (centralizer {ζ} ⊓ centralizer {a' } : Subgroup M))) ?_) hD
    · obtain ⟨hw1, hw2⟩ := Subgroup.mem_inf.mp w.2
      rw [mem_centralizer_singleton_iff] at hw1 hw2
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_centralizer_singleton_iff]
        calc g⁻¹ * w * g * ζ = g⁻¹ * (w * (g * ζ * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * ζ * g⁻¹) * w) * g := by rw [hw1]
          _ = ζ * (g⁻¹ * w * g) := by group
      · rw [mem_centralizer_singleton_iff]
        have hw2' : (w : M) * (g * a' * g⁻¹) = (g * a' * g⁻¹) * (w : M) := by
          rw [← hyeq]; exact hw2
        calc g⁻¹ * w * g * a' = g⁻¹ * (w * (g * a' * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * a' * g⁻¹) * w) * g := by rw [hw2']
          _ = a' * (g⁻¹ * w * g) := by group
    · intro p q h
      have := congrArg Subtype.val h
      exact Subtype.ext (by simpa using this)

end Abstract


section Concrete

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore

theorem card_cent_le_29_Fi24 (x : CFSG.Sporadic.Fi24.J) (hx : orderOf x = 29) :
    Nat.card (centralizer ({x} : Set CFSG.Sporadic.Fi24.J)) ≤ 29 := by
  obtain ⟨i, t, ht⟩ := Fi24D.rep_cover x
  have hxe : x = t⁻¹ * Fi24D.rep i * t⁻¹⁻¹ := by
    rw [inv_inv, ← ht]; group
  have hord : orderOf (Fi24D.rep i) = 29 := by
    rw [← ht]
    have := MulEquiv.orderOf_eq (MulAut.conj t) x
    simpa [mul_assoc] using this.trans hx
  have h29 : ∀ i : Fin 108, Fi24D.ordT i = 29 → Fi24D.cenT i = 29 := by decide +kernel
  have := h29 i (by rw [← Fi24D.rep_orderOf]; exact hord)
  rw [hxe]
  refine (card_cent_conj_le _ _).trans ?_
  rw [Fi24D.cent_eq, this]

/-- Every element `y` of order `29` of the Monster commutes with some `u` of order `3`
with `|C(u) ∩ C(y)| ≤ 87` (`u ~ 3A`, `C(u) → Fi24'`, `C_{Fi24'}(29) = 29`). -/
theorem exists_u3_cent29 : ∀ y : Gmat, orderOf y = 29 → ∃ u : Gmat, orderOf u = 3 ∧
    u * y = y * u ∧
    Nat.card (Subgroup.centralizer {u} ⊓ Subgroup.centralizer {y} : Subgroup Gmat) ≤ 87 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hG : Gmat = AutO := CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  let e : Gmat ≃* MGriess := MulEquiv.subgroupCongr hG
  haveI : Finite MGriess := Finite.of_equiv _ e.toEquiv
  have hcard : Nat.card MGriess = CFSG.Open.monsterOrder := by
    rw [← Nat.card_congr e.toEquiv, CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  have hM : ¬ 29 ^ 2 ∣ Nat.card MGriess := by
    rw [hcard]; norm_num [CFSG.Open.monsterOrder]
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have hk := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG hk
  let φ : Subgroup.centralizer ({zetaM hG} : Set MGriess) →* CFSG.Sporadic.Fi24.J :=
    (coverHom (yMc hG) yJ hk).comp (MulEquiv.subgroupCongr hc).toMonoidHom
  have hφ : Function.Surjective φ :=
    (coverHom_surjective hk yJ_surjective).comp (MulEquiv.subgroupCongr hc).surjective
  have hJ29 : 29 ∣ Nat.card CFSG.Sporadic.Fi24.J := by
    rw [card_J]; decide +kernel
  have key := exists_u3_of_cover hM hζ3 φ hφ
    (fun k hk1 => (hker _).1 hk1) card_cent_le_29_Fi24 hJ29
  intro y hy
  obtain ⟨u, hu3, huy, hD⟩ := key (e y) (by rw [MulEquiv.orderOf_eq]; exact hy)
  refine ⟨e.symm u, by rw [MulEquiv.orderOf_eq]; exact hu3, ?_, ?_⟩
  · apply e.injective
    simpa using huy
  · refine le_trans (Nat.card_le_card_of_injective
      (fun w => (⟨e w, ?_⟩ : (Subgroup.centralizer {u} ⊓ Subgroup.centralizer {e y} :
        Subgroup MGriess))) ?_) hD
    · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp w.2
      rw [Subgroup.mem_centralizer_singleton_iff] at h1 h2
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩ <;> rw [Subgroup.mem_centralizer_singleton_iff]
      · have := congrArg e h1
        simpa using this
      · have := congrArg e h2
        simpa using this
    · intro a b h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))

end Concrete

end CFSG.LeanEval.Ore.M.BigPair
