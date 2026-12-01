module

public import LeanEval.FiveTransitive.LieCGeoTv
public import LeanEval.FiveTransitive.LieCGeoGen
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

public section

/-!
# The Burnside argument for the index of subgroups of `P₁` containing `E` (`SpGeo.hL''`)
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

section Abstract

variable {K : Type} [Field K] {G Ω : Type} [Group G] [MulAction G Ω]

/-- If one nonzero `T a₀` acts trivially, all `T a` do. -/
theorem bur_triv_of_triv (h2 : (2 : K) ≠ 0) (T : K → G) (hadd : ∀ a b, T a * T b = T (a + b))
    (hzero : T 0 = 1) (hconj : ∀ c a : K, c ≠ 0 → ∃ h : G, h * T a * h⁻¹ = T (c ^ 2 * a))
    (a0 : K) (ha0 : a0 ≠ 0) (htriv : ∀ x : Ω, T a0 • x = x) : ∀ a, ∀ x : Ω, T a • x = x := by
  have hneg : ∀ a, (∀ x : Ω, T a • x = x) → ∀ x : Ω, T (-a) • x = x := by
    intro a ha x
    have h1 : T (-a) * T a = 1 := by rw [hadd, neg_add_cancel, hzero]
    calc T (-a) • x = T (-a) • (T a • x) := by rw [ha x]
      _ = (T (-a) * T a) • x := (mul_smul _ _ _).symm
      _ = x := by rw [h1, one_smul]
  have hsq : ∀ c : K, ∀ x : Ω, T (c ^ 2 * a0) • x = x := by
    intro c x
    by_cases hc : c = 0
    · subst hc; simp [hzero]
    · obtain ⟨h, hh⟩ := hconj c a0 hc
      rw [← hh]
      calc (h * T a0 * h⁻¹) • x = h • (T a0 • (h⁻¹ • x)) := by simp [mul_smul]
        _ = x := by rw [htriv, smul_inv_smul]
  intro a x
  set u := a / a0 with hu
  have h2' : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
  have : a = ((u + 1) / 2) ^ 2 * a0 + -(((u - 1) / 2) ^ 2 * a0) := by
    rw [hu]; field_simp; ring
  rw [this, ← hadd]
  calc (T (((u + 1) / 2) ^ 2 * a0) * T (-(((u - 1) / 2) ^ 2 * a0))) • x
      = T (((u + 1) / 2) ^ 2 * a0) • (T (-(((u - 1) / 2) ^ 2 * a0)) • x) := mul_smul _ _ _
    _ = x := by rw [hneg _ (hsq _) x, hsq]

/-- The Burnside counting. -/
theorem bur_abstract [Fintype K] [Fintype Ω] [Nonempty Ω] (h2 : (2 : K) ≠ 0) (T : K → G)
    (hadd : ∀ a b, T a * T b = T (a + b))
    (hzero : T 0 = 1) (hconj : ∀ c a : K, c ≠ 0 → ∃ h : G, h * T a * h⁻¹ = T (c ^ 2 * a))
    (ht : 2 * Fintype.card Ω < Fintype.card K + 1) : ∀ a, ∀ x : Ω, T a • x = x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, x1, hx1⟩ := hcon
  have hnt : ∀ a0 : K, a0 ≠ 0 → ∃ x : Ω, T a0 • x ≠ x := by
    intro a0 ha0
    by_contra hh
    push Not at hh
    exact hx1 (bur_triv_of_triv h2 T hadd hzero hconj a0 ha0 hh a1 x1)
  let fix : K → ℕ := fun a => (Finset.univ.filter fun x : Ω => T a • x = x).card
  set t := Fintype.card Ω with ht_def
  set q := Fintype.card K with hq_def
  have hrc : ringChar K ≠ 2 := by
    intro h
    apply h2
    have := (ringChar.spec K 2).mpr (by simp [h])
    simpa using this
  have hodd : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hrc)
  obtain ⟨m, hm⟩ := hodd
  have hfix0 : fix 0 = t := by simp [fix, hzero]; rfl
  have hfixlt : ∀ a, a ≠ 0 → fix a < t := by
    intro a ha
    obtain ⟨x, hx⟩ := hnt a ha
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have := hsub (Finset.mem_univ x)
    simp at this
    exact hx this
  have hfixconj : ∀ c a : K, c ≠ 0 → fix (c ^ 2 * a) = fix a := by
    intro c a hc
    obtain ⟨h, hh⟩ := hconj c a hc
    apply Finset.card_bij (fun x _ => h⁻¹ • x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hh] at hx
      have : h • (T a • (h⁻¹ • x)) = h • (h⁻¹ • x) := by
        calc h • (T a • (h⁻¹ • x)) = (h * T a * h⁻¹) • x := by simp [mul_smul]
          _ = x := hx
          _ = h • (h⁻¹ • x) := by rw [smul_inv_smul]
      exact MulAction.injective h this
    · intro x _ y _ hxy
      simpa using hxy
    · intro y hy
      refine ⟨h • y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [← hh]
      calc (h * T a * h⁻¹) • (h • y) = h • (T a • y) := by simp [mul_smul]
        _ = h • y := by rw [hy]
  -- Burnside
  let ψ : Multiplicative K →* G :=
    { toFun := fun a => T a.toAdd, map_one' := hzero, map_mul' := fun a b => (hadd _ _).symm }
  letI : MulAction (Multiplicative K) Ω := MulAction.compHom Ω ψ
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative K) Ω
  set o := Fintype.card (Quotient (orbitRel (Multiplicative K) Ω)) with ho
  have ho_le : o ≤ t := Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective
  have hcardA : Fintype.card (Multiplicative K) = q := Fintype.card_congr Multiplicative.toAdd
  have hsum : ∑ a : K, fix a = o * q := by
    rw [← hcardA, ← hB, ← Equiv.sum_comp Multiplicative.toAdd (fun a => fix a)]
    apply Finset.sum_congr rfl
    intro g _
    rw [Fintype.card_subtype]
    rfl
  have hsplit : ∑ a : K, fix a = t + ∑ a ∈ Finset.univ.erase 0, fix a := by
    rw [← hfix0]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  obtain ⟨n0, hn0⟩ := FiniteField.exists_nonsquare hrc
  have hn00 : n0 ≠ 0 := by rintro rfl; exact hn0 (IsSquare.zero)
  set s := fix 1 with hs
  set ν := fix n0 with hν
  have hF : ∀ a, a ≠ 0 → fix a = if IsSquare a then s else ν := by
    intro a ha
    split_ifs with hsq
    · obtain ⟨c, hc⟩ := hsq
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact ha hc
      have := hfixconj c 1 hc0
      rw [hs, ← this, hc]; congr 1; ring
    · have hne : ((quadraticChar K) a) * (quadraticChar K) n0 = 1 := by
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hn0]
        norm_num
      rw [← map_mul] at hne
      obtain ⟨d, hd⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero ha hn00)).mp hne
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd; tauto
      have := hfixconj (d / n0) n0 (div_ne_zero hd0 hn00)
      rw [hν, ← this]; congr 1
      field_simp
      have : a * n0 = d ^ 2 := by rw [hd]; ring
      first | linear_combination this | linear_combination n0 * this
  have hchi : ∑ a : K, (quadraticChar K) a = 0 := quadraticChar_sum_zero hrc
  have hchi' : ∑ a ∈ Finset.univ.erase 0, (quadraticChar K) a = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hchi
    simpa using hchi
  have hcard_erase : (Finset.univ.erase (0 : K)).card = q - 1 := by
    simp [Finset.card_erase_of_mem, hq_def]
  have h2F : (2 : ℤ) * ∑ a ∈ Finset.univ.erase 0, (fix a : ℤ) = ((s : ℤ) + ν) * (q - 1) := by
    have : ∀ a ∈ Finset.univ.erase (0 : K),
        (2 : ℤ) * (fix a : ℤ) = ((s : ℤ) + ν) + ((s : ℤ) - ν) * (quadraticChar K) a := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [hF a ha0]
      split_ifs with hsq
      · rw [(quadraticChar_one_iff_isSquare ha0).mpr hsq]; ring
      · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hchi']
    simp [hcard_erase]
    have : 1 ≤ q := Fintype.card_pos
    rw [Nat.cast_sub this]; push_cast; ring
  have hs_lt : (s : ℤ) ≤ t - 1 := by
    have := hfixlt 1 one_ne_zero; omega
  have hν_lt : (ν : ℤ) ≤ t - 1 := by
    have := hfixlt n0 hn00; omega
  have hsum' : (o : ℤ) * q = t + ∑ a ∈ Finset.univ.erase 0, (fix a : ℤ) := by
    have := hsum; rw [hsplit] at this
    exact_mod_cast this.symm
  have hqm : (q : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  have htm : (t : ℤ) ≤ m := by omega
  have ht1 : (1 : ℤ) ≤ t := by have : 0 < t := Fintype.card_pos; omega
  have hole : (o : ℤ) ≤ t := by exact_mod_cast ho_le
  have key : (m : ℤ) * (2 * o - s - ν) = t - o := by
    have h2F' := h2F
    rw [hqm] at h2F' hsum'
    nlinarith
  rcases eq_or_lt_of_le hole with heq | hlt
  · rw [heq] at key
    have hm1 : (1 : ℤ) ≤ m := le_trans ht1 htm
    nlinarith
  · have hpos : 0 < (m : ℤ) * (2 * o - s - ν) := by rw [key]; omega
    have hd : 0 < (2 * (o : ℤ) - s - ν) := pos_of_mul_pos_right hpos (by omega)
    have hmm : (m : ℤ) ≤ (m : ℤ) * (2 * o - s - ν) := by nlinarith
    have hot : (o : ℤ) = 0 := by omega
    rw [hot, zero_mul] at hsum'
    have h0 : (0 : ℤ) ≤ ∑ a ∈ Finset.univ.erase 0, (fix a : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
    omega

end Abstract

section Main

variable {K : Type} [Field K] (k : ℕ)

/-- Black box (to be provided by the geometry workers): partner in `W`. -/
theorem bur_exists_partner_W {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (hw0 : w ≠ 0) :
    ∃ w'', IsW k w'' ∧ B w w'' = 1 :=
  exists_partner_W' k hw hw0

/-- Black box: torus conjugation. -/
theorem bur_torus_conj {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (hw'' : IsW k w'')
    (hB : B w w'' = 1) (c : Kˣ) (a : K) :
    ∃ h : ↥(P1g k K), h * ⟨tvLift k w a, tvLift_mem_P1g k hw a⟩ * h⁻¹ =
      ⟨tvLift k w ((c : K) ^ 2 * a), tvLift_mem_P1g k hw _⟩ := by
  obtain ⟨h, hh, he⟩ := torus_conj' k hw hw'' hB c a
  exact ⟨⟨h, hh⟩, Subtype.ext he⟩

/-- Black box: generation of `P₁`. -/
theorem bur_P1g_gen [Finite K] (h2 : (2 : K) ≠ 0) (H : Subgroup ↥(P1g k K)) (hE : E' k K ≤ H)
    (hT : ∀ (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (hw : IsW k w) (a : K),
      (⟨tvLift k w a, tvLift_mem_P1g k hw a⟩ : ↥(P1g k K)) ∈ H) : H = ⊤ :=
  P1g_gen' h2 H hE hT

/-- The Burnside argument. -/
theorem hL'' [Finite K] (h2 : (2 : K) ≠ 0) (hk : 1 ≤ k) :
    ∀ K' : Subgroup ↥(P1g k K), E' k K ≤ K' → K' ≠ ⊤ → (Nat.card K + 1) / 2 ≤ K'.index := by
  classical
  intro K' hE hne
  by_contra hlt
  push Not at hlt
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite ↥(P1g k K) := inferInstance
  haveI : Fintype (↥(P1g k K) ⧸ K') := Fintype.ofFinite _
  have hidx : K'.index = Fintype.card (↥(P1g k K) ⧸ K') := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hq : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have ht : 2 * Fintype.card (↥(P1g k K) ⧸ K') < Fintype.card K + 1 := by omega
  have hmem : ∀ (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (hw : IsW k w) (a : K),
      (⟨tvLift k w a, tvLift_mem_P1g k hw a⟩ : ↥(P1g k K)) ∈ K' := by
    intro w hw a
    by_cases hw0 : w = 0
    · subst hw0
      have : (⟨tvLift k 0 a, tvLift_mem_P1g k hw a⟩ : ↥(P1g k K)) = 1 := by
        apply Subtype.ext; apply Subtype.ext; apply Units.ext
        apply matrix_ext_mulVec; intro x
        have h := tvLift_mulVec k 0 x a
        simp only [Subgroup.coe_mk, Subgroup.coe_one, OneMemClass.coe_one, Units.val_one, Matrix.one_mulVec]
        simpa using h
      rw [this]; exact K'.one_mem
    · obtain ⟨w'', hw'', hB⟩ := bur_exists_partner_W k hw hw0
      have := bur_abstract h2 (G := ↥(P1g k K)) (Ω := ↥(P1g k K) ⧸ K')
        (fun a => ⟨tvLift k w a, tvLift_mem_P1g k hw a⟩)
        (fun a b => Subtype.ext (tvLift_mul k w a b))
        (Subtype.ext (tvLift_zero k w))
        (fun c a hc => by
          obtain ⟨h, hh⟩ := bur_torus_conj k hw hw'' hB (Units.mk0 c hc) a
          exact ⟨h, by simpa using hh⟩) ht a ((1 : ↥(P1g k K)) : ↥(P1g k K) ⧸ K')
      simpa [QuotientGroup.eq] using this
  exact hne (bur_P1g_gen k h2 K' hE hmem)

end Main

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
