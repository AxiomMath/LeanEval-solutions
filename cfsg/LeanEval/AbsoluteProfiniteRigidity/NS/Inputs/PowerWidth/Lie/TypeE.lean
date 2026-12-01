module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Torus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num

/-! # Types E6, E7, E8 (node `pw-lie-e`; see `tasks/pw-lie-e.md`) -/

public noncomputable section

namespace NikolovSegal.PowerWidth

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.E TauCeti

section torus

variable {τ : Tag} {K : Type} [Field K]

theorem adjD_pow (i : Fin τ.rank) (s : Kˣ) (e : ℕ) :
    (adjD τ K i s) ^ e = adjD τ K i (s ^ e) := by
  induction e with
  | zero => exact Subtype.ext (by simp [adjD, torusElt_one])
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    exact Subtype.ext (torusElt_mul i _ _).symm

theorem adjD_comm (i j : Fin τ.rank) (s s' : Kˣ) : Commute (adjD τ K i s) (adjD τ K j s') :=
  Subtype.ext (torusElt_mul_comm i j s s')

theorem ofFn_prod_pow_eq_one {G : Type*} [Group G] {e : ℕ} :
    ∀ {r : ℕ} (a : Fin r → G), (∀ m m', Commute (a m) (a m')) → (∀ m, a m ^ e = 1) →
      (List.ofFn a).prod ^ e = 1
  | 0, a, _, _ => by simp
  | r + 1, a, hc, ha => by
    rw [List.ofFn_succ, List.prod_cons]
    have h1 : Commute (a 0) (List.ofFn fun m : Fin r => a m.succ).prod :=
      Commute.list_prod_right _ _ (by
        intro y hy
        obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hy
        exact hc _ _)
    rw [h1.mul_pow, ha 0, one_mul]
    exact ofFn_prod_pow_eq_one _ (fun m m' => hc _ _) (fun m => ha _)

/-- `ex_torus_aux` with the order of the torus element controlled. -/
theorem ex_torus_order (τ : Tag) (d : ℕ) (B : Fin τ.rank → Fin τ.rank → ℤ)
    (hB : ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then (d : ℤ) else 0)
    (K : Type) [Field K] (k : Fin τ.rank) (κ : Kˣ) : ∃ h : adjointGroup τ K,
      (∀ (j : Fin τ.rank) (t : K),
        h * adjX τ K j t * h⁻¹ = adjX τ K j ((if j = k then ((κ ^ d : Kˣ) : K) else 1) * t) ∧
        h * adjY τ K j t * h⁻¹ = adjY τ K j ((if j = k then (((κ ^ d)⁻¹ : Kˣ) : K) else 1) * t)) ∧
      ∀ e : ℕ, κ ^ e = 1 → h ^ e = 1 := by
  refine ⟨(List.ofFn fun m => adjD τ K (id m) (κ ^ B k m)).prod, fun j t => ?_, ?_⟩
  · have H := torAct_prod τ K τ.rank id (fun m => κ ^ B k m) j t
    have e1 : (∏ m, (((κ ^ B k m) ^ τ.cartan m j : Kˣ) : K)) =
        if j = k then ((κ ^ d : Kˣ) : K) else 1 := by
      rw [← Units.coe_prod, prod_zpow_cartan, hB]
      split_ifs <;> simp
    have e2 : (∏ m, (((κ ^ B k m) ^ (-τ.cartan m j) : Kˣ) : K)) =
        if j = k then (((κ ^ d)⁻¹ : Kˣ) : K) else 1 := by
      rw [← Units.coe_prod]
      have : ∏ m, ((κ ^ B k m) ^ (-τ.cartan m j) : Kˣ) = (∏ m, (κ ^ B k m) ^ τ.cartan m j)⁻¹ := by
        rw [← Finset.prod_inv_distrib]; simp
      rw [this, prod_zpow_cartan, hB]
      split_ifs <;> simp
    simp only [id] at H
    rw [e1, e2] at H
    exact H
  · intro e he
    refine ofFn_prod_pow_eq_one _ (fun m m' => adjD_comm _ _ _ _) (fun m => ?_)
    rw [adjD_pow]
    have : (κ ^ B k m) ^ e = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
    rw [this]
    exact Subtype.ext (by simp [adjD, torusElt_one])

end torus

theorem rootElt_add (τ : Tag) (K : Type) [Field K] (sg : Bool) (k : Fin τ.rank) (a b : K) :
    rootElt τ K sg k (a + b) = rootElt τ K sg k a * rootElt τ K sg k b := by
  unfold rootElt
  split_ifs
  · exact Subtype.ext (yUnit_add k a b)
  · exact Subtype.ext (xUnit_add k a b)

theorem rootElt_isPowProd_of_cartan (q : ℕ) (hq : 0 < q) (τ : Tag) (d : ℕ) (hd0 : 0 < d)
    (hd3 : d ≤ 3) (B : Fin τ.rank → Fin τ.rank → ℤ)
    (hB : ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then (d : ℤ) else 0) :
    ∃ K₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
      ∀ (sg : Bool) (k : Fin τ.rank) (t : K), IsPowProd q 2 (rootElt τ K sg k t) := by
  obtain ⟨K₁, hK₁⟩ := exists_coprime_dvd_large q 3 hq
  refine ⟨K₁, fun K _ _ hK sg k t => ?_⟩
  by_cases hp : ringChar K ∣ q
  · letI : Fintype K := Fintype.ofFinite K
    haveI : CharP K (ringChar K) := ringChar.charP K
    obtain ⟨n, hpr, hn⟩ := FiniteField.card K (ringChar K)
    obtain ⟨e, hedvd, hecop, he3⟩ := hK₁ (ringChar K) n hpr hp (by
      rw [← hn, ← Nat.card_eq_fintype_card]; exact hK)
    have hcard : Nat.card Kˣ = ringChar K ^ (n : ℕ) - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hn]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hog : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    have hpos : 0 < Nat.card Kˣ := Nat.card_pos
    have hedvd' : e ∣ Nat.card Kˣ := hcard ▸ hedvd
    obtain ⟨m, hm⟩ := hedvd'
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm; omega
      · exact h
    set lam : Kˣ := g ^ m with hlam
    have hol : orderOf lam = e := by
      rw [hlam, orderOf_pow_of_dvd hm0.ne' (by rw [hog, hm]; exact Dvd.intro_left _ rfl), hog, hm]
      have : 0 < e := by rcases Nat.eq_zero_or_pos e with h | h <;> [(rw [h] at hm; omega); exact h]
      rw [Nat.mul_div_cancel _ hm0]
    have hlamd : lam ^ d ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hol] at this
      have := Nat.le_of_dvd hd0 this
      omega
    obtain ⟨h, hact, hord⟩ := ex_torus_order τ d B hB K k lam
    have hh : h ^ e = 1 := hord e (by rw [← hol]; exact pow_orderOf_eq_one lam)
    have ht : Nat.Coprime (orderOf h) q :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hh) hecop
    cases sg
    · refine isPowProd_two_of_scalar (rootElt τ K false k) (rootElt_add τ K false k) h
        ((lam ^ d : Kˣ) : K) ?_ (fun s => ?_) ht t
      · exact fun h1 => hlamd (Units.val_eq_one.1 h1)
      · have := (hact k s).1
        simpa [rootElt, adjX] using this
    · refine isPowProd_two_of_scalar (rootElt τ K true k) (rootElt_add τ K true k) h
        (((lam ^ d)⁻¹ : Kˣ) : K) ?_ (fun s => ?_) ht t
      · exact fun h1 => hlamd (inv_eq_one.1 (Units.val_eq_one.1 h1))
      · have := (hact k s).2
        simpa [rootElt, adjY] using this
  · exact (isPowProd_one_of_additive (rootElt τ K sg k) (rootElt_add τ K sg k) hp t).mono
      (by norm_num)

theorem powWidth_adjoint_of_cartan (q : ℕ) (hq : 0 < q) (τ : Tag) (d : ℕ) (hd0 : 0 < d)
    (hd3 : d ≤ 3) (B : Fin τ.rank → Fin τ.rank → ℤ)
    (hB : ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then (d : ℤ) else 0) :
    ∃ N K₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
      PowWidthLE (adjointGroup τ K) q N := by
  obtain ⟨N, hN⟩ := ex_decomp τ
  obtain ⟨K₀, hK₀⟩ := rootElt_isPowProd_of_cartan q hq τ d hd0 hd3 B hB
  refine ⟨N * 2, K₀, fun K _ _ hK x => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN K
  obtain ⟨t, ht⟩ := hg x
  have : IsProdOf {y : adjointGroup τ K | IsPowProd q 2 y} N x :=
    ⟨fun j => g j * rootElt τ K (sg j) (k j) (t j) * (g j)⁻¹,
      fun j => (hK₀ K hK (sg j) (k j) (t j)).conj (g j), ht⟩
  exact this.isPowProd (fun y hy => hy)

theorem powWidth_adjoint (q : ℕ) (hq : 0 < q) (τ : Tag) (hτ : IsE τ) :
    ∃ N K₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
      PowWidthLE (adjointGroup τ K) q N := by
  obtain ⟨d, hd0, hd3, B, hB⟩ := ex_torus_cartan τ hτ
  exact powWidth_adjoint_of_cartan q hq τ d hd0 hd3 B hB

theorem typeE_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ q', i = .E6 q') ∨ (∃ q', i = .E7 q') ∨ (∃ q', i = .E8 q')) := by
  obtain ⟨N6, K6, h6⟩ := powWidth_adjoint q hq Tag.E6 (Or.inl rfl)
  obtain ⟨N7, K7, h7⟩ := powWidth_adjoint q hq Tag.E7 (Or.inr (Or.inl rfl))
  obtain ⟨N8, K8, h8⟩ := powWidth_adjoint q hq Tag.E8 (Or.inr (Or.inr rfl))
  set K₀ := max K6 (max K7 K8) with hK₀
  have hfin := Quasisimple.LieOut.finite_primePower K₀
  refine ⟨max N6 (max N7 N8),
    ((fun q' => LieTypeIndex.E6 q') '' {q' | q'.card ≤ K₀}) ∪
      (((fun q' => LieTypeIndex.E7 q') '' {q' | q'.card ≤ K₀}) ∪
        ((fun q' => LieTypeIndex.E8 q') '' {q' | q'.card ≤ K₀})),
    (hfin.image _).union ((hfin.image _).union (hfin.image _)), ?_⟩
  intro d hd hdE
  obtain ⟨τ, K, _, _, hτ, hcard, ⟨e⟩⟩ := bridgeE d hd
  have hK : K₀ < Nat.card K := by
    by_contra hle
    push Not at hle
    apply hdE
    rw [hcard] at hle
    rcases hd with ⟨q', hq'⟩ | ⟨q', hq'⟩ | ⟨q', hq'⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_E6]
      exact Or.inl ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_E7]
      exact Or.inr (Or.inl ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩)
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_E8]
      exact Or.inr (Or.inr ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩)
  refine PowWidthLE.of_mulEquiv e.symm ?_
  rcases hτ with rfl | rfl | rfl
  · exact (h6 K (lt_of_le_of_lt (le_max_left _ _) hK)).mono (le_max_left _ _)
  · exact (h7 K (lt_of_le_of_lt ((le_max_left K7 K8).trans (le_max_right _ _)) hK)).mono
      ((le_max_left N7 N8).trans (le_max_right _ _))
  · exact (h8 K (lt_of_le_of_lt ((le_max_right K7 K8).trans (le_max_right _ _)) hK)).mono
      ((le_max_right N7 N8).trans (le_max_right _ _))

end NikolovSegal.PowerWidth
