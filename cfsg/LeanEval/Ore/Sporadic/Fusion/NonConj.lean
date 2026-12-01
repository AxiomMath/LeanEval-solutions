module

public import LeanEval.Ore.Sporadic.Fusion.Cert
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Non-conjugacy from the fusion double count

* `le_card_centralizer_of_exact`: if the pairwise non-conjugate `k j ∈ K` have
  `|C_K (k j)| ≤ c j`, each `c j ∣ |K|` and `∑ |K| / c j = |K|`, then the bounds are exact:
  `c j ≤ |C_K (k j)|`.
* `card_centralizer_eq_of_isConj`: conjugate elements have centralisers of equal order.
* `not_isConj_of_cent_lt`: `g` is not conjugate to `g'` if a `K`-class fusing to `g` has centraliser
  (in `K`) larger than a bound for `|C_G (g')|`.
* `not_isConj_of_fusion_sum`: if `g ~ g'` then the `K`-classes fusing to either one all fuse to `g`,
  so `|C_G g| · (∑ + ∑') ≤ F |K|`; a lower bound `L ≤ |C_G g|` contradicts when
  `F |K| < L (∑ + ∑')`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem card_centralizer_eq_of_isConj {a b : G} (h : IsConj a b) :
    Nat.card (Subgroup.centralizer {a}) = Nat.card (Subgroup.centralizer {b}) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  subst hc
  refine Nat.card_congr
    { toFun := fun z => ⟨c * z.1 * c⁻¹, ?_⟩
      invFun := fun z => ⟨c⁻¹ * z.1 * c, ?_⟩
      left_inv := fun z => by ext; simp [mul_assoc]
      right_inv := fun z => by ext; simp [mul_assoc] }
  · have := (mem_centralizer_singleton_iff' a z.1).1 z.2
    rw [mem_centralizer_singleton_iff']
    calc (c * z.1 * c⁻¹)⁻¹ * (c * a * c⁻¹) * (c * z.1 * c⁻¹)
        = c * (z.1⁻¹ * a * z.1) * c⁻¹ := by group
      _ = c * a * c⁻¹ := by rw [this]
  · have := (mem_centralizer_singleton_iff' (c * a * c⁻¹) z.1).1 z.2
    rw [mem_centralizer_singleton_iff']
    calc (c⁻¹ * z.1 * c)⁻¹ * a * (c⁻¹ * z.1 * c)
        = c⁻¹ * (z.1⁻¹ * (c * a * c⁻¹) * z.1) * c := by group
      _ = a := by rw [this]; group

/-- Exactness of the centraliser bounds when the class sizes already fill the group. -/
theorem le_card_centralizer_of_exact [Finite G] {ι : Type*} [Fintype ι] (k : ι → G) (c : ι → ℕ)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (k i) (k j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {k j}) ≤ c j)
    (hdvd : ∀ j, c j ∣ Nat.card G) (hsum : ∑ j, Nat.card G / c j = Nat.card G) (j : ι) :
    c j ≤ Nat.card (Subgroup.centralizer {k j}) := by
  classical
  have := Fintype.ofFinite G
  have hG : 0 < Nat.card G := Nat.card_pos
  set a : ι → ℕ := fun j => Nat.card (Subgroup.centralizer {k j}) with ha
  have hapos : ∀ j, 0 < a j := fun j => Nat.card_pos
  have hadvd : ∀ j, a j ∣ Nat.card G := fun j => Subgroup.card_subgroup_dvd_card _
  let cl : ι → Finset G := fun j => Finset.univ.filter (fun x : G => IsConj (k j) x)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint cl := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hne i j hij (hi.trans hj.symm)
  have h1 : ∑ j, (cl j).card ≤ Nat.card G := by
    rw [← Finset.card_biUnion hdisj, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have h2 : ∀ j, Nat.card G / a j ≤ (cl j).card := fun j => by
    refine (card_div_le_card_conj_class (k j) (a j) le_rfl).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 : ∀ j, Nat.card G / c j ≤ Nat.card G / a j := fun j =>
    Nat.div_le_div_left (hc j) (hapos j)
  have hchain : ∑ j, Nat.card G / c j ≤ ∑ j, Nat.card G / a j := Finset.sum_le_sum fun j _ => h3 j
  have hchain2 : ∑ j, Nat.card G / a j ≤ ∑ j, (cl j).card := Finset.sum_le_sum fun j _ => h2 j
  have heq : ∑ j, Nat.card G / c j = ∑ j, Nat.card G / a j := by
    apply le_antisymm hchain
    calc ∑ j, Nat.card G / a j ≤ ∑ j, (cl j).card := hchain2
      _ ≤ Nat.card G := h1
      _ = ∑ j, Nat.card G / c j := hsum.symm
  have hj : Nat.card G / c j = Nat.card G / a j :=
    (Finset.sum_eq_sum_iff_of_le fun j _ => h3 j).1 heq j (Finset.mem_univ j)
  have e1 := Nat.mul_div_cancel' (hdvd j)
  have e2 := Nat.mul_div_cancel' (hadvd j)
  have hq : 0 < Nat.card G / a j := Nat.div_pos (Nat.le_of_dvd hG (hadvd j)) (hapos j)
  have : c j = a j := by
    apply Nat.eq_of_mul_eq_mul_right hq
    calc c j * (Nat.card G / a j) = c j * (Nat.card G / c j) := by rw [hj]
      _ = a j * (Nat.card G / a j) := by rw [e1, e2]
  exact this.le

variable {K : Subgroup G}

theorem card_centralizer_K_le [Finite G] (k : K) :
    Nat.card (Subgroup.centralizer {k}) ≤ Nat.card (Subgroup.centralizer {(k : G)}) := by
  refine Nat.card_le_card_of_injective (fun z => ⟨(z.1 : G), ?_⟩) ?_
  · have := (mem_centralizer_singleton_iff' k z.1).1 z.2
    rw [mem_centralizer_singleton_iff']
    exact congrArg Subtype.val this
  · intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext this)

/-- `g ≁ g'` as soon as `|C_G g'| ≤ C'` while a `K`-element conjugate to `g` has `K`-centraliser
of order `≥ L > C'`. -/
theorem not_isConj_of_cent_lt [Finite G] {g g' : G} (k : K) (hk : IsConj (k : G) g) (L C' : ℕ)
    (hL : L ≤ Nat.card (Subgroup.centralizer {k})) (hC' : Nat.card (Subgroup.centralizer {g'}) ≤ C')
    (hlt : C' < L) : ¬ IsConj g g' := by
  intro h
  have h1 := card_centralizer_K_le (G := G) (K := K) k
  have h2 := card_centralizer_eq_of_isConj (hk.trans h)
  omega

/-- **Fusion double count for a conjugate pair.**  If `g ~ g'` then the `K`-classes fusing to `g`
and those fusing to `g'` all fuse to `g`, so `|C_G g| · (∑ + ∑') ≤ F |K|`; with a lower bound
`L ≤ |C_K (k j₀)| ≤ |C_G g|` this contradicts `F |K| < L (∑ + ∑')`. -/
theorem not_isConj_of_fusion_sum [Finite G] (g g' : G) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (k : ι → K) (k' : ι' → K) (c : ι → ℕ) (c' : ι' → ℕ)
    (hk : ∀ j, IsConj (k j : G) g) (hk' : ∀ j, IsConj (k' j : G) g')
    (hne : ∀ i j : ι ⊕ ι', i ≠ j → ¬ IsConj (Sum.elim k k' i) (Sum.elim k k' j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {Sum.elim k k' j}) ≤ Sum.elim c c' j)
    {X : Type*} [MulAction G X] [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) (F : ℕ) (hF : Nat.card {x : X // g • x = x} ≤ F)
    (j₀ : ι) (L : ℕ) (hL : L ≤ Nat.card (Subgroup.centralizer {k j₀}))
    (hlt : F * Nat.card K < L * (∑ j, Nat.card K / c j + ∑ j, Nat.card K / c' j)) :
    ¬ IsConj g g' := by
  intro h
  have hall : ∀ j : ι ⊕ ι', IsConj ((Sum.elim k k' j : K) : G) g := by
    rintro (j | j)
    · exact hk j
    · exact (hk' j).trans h.symm
  have h1 := card_centralizer_mul_sum_le K g (Sum.elim k k') (Sum.elim c c') hall hne hc x₀ hK F hF
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  have h2 : L ≤ Nat.card (Subgroup.centralizer {g}) :=
    hL.trans ((card_centralizer_K_le (k j₀)).trans (card_centralizer_eq_of_isConj (hk j₀)).le)
  have h3 := Nat.mul_le_mul_right (∑ j, Nat.card K / c j + ∑ j, Nat.card K / c' j) h2
  omega

/-- Same as `not_isConj_of_fusion_sum` with the lower bound `L ≤ |C_G g|` given directly. -/
theorem not_isConj_of_fusion_sum_L [Finite G] (g g' : G) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (k : ι → K) (k' : ι' → K) (c : ι → ℕ) (c' : ι' → ℕ)
    (hk : ∀ j, IsConj (k j : G) g) (hk' : ∀ j, IsConj (k' j : G) g')
    (hne : ∀ i j : ι ⊕ ι', i ≠ j → ¬ IsConj (Sum.elim k k' i) (Sum.elim k k' j))
    (hc : ∀ j, Nat.card (Subgroup.centralizer {Sum.elim k k' j}) ≤ Sum.elim c c' j)
    {X : Type*} [MulAction G X] [MulAction.IsPretransitive G X] (x₀ : X)
    (hK : MulAction.stabilizer G x₀ = K) (F : ℕ) (hF : Nat.card {x : X // g • x = x} ≤ F)
    (L : ℕ) (hL : L ≤ Nat.card (Subgroup.centralizer {g}))
    (hlt : F * Nat.card K < L * (∑ j, Nat.card K / c j + ∑ j, Nat.card K / c' j)) :
    ¬ IsConj g g' := by
  intro h
  have hall : ∀ j : ι ⊕ ι', IsConj ((Sum.elim k k' j : K) : G) g := by
    rintro (j | j)
    · exact hk j
    · exact (hk' j).trans h.symm
  have h1 := card_centralizer_mul_sum_le K g (Sum.elim k k') (Sum.elim c c') hall hne hc x₀ hK F hF
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  have h3 := Nat.mul_le_mul_right (∑ j, Nat.card K / c j + ∑ j, Nat.card K / c' j) hL
  omega

/-- A commuting element outside `⟨g⟩` doubles the lower bound: `2 · ord g ≤ |C_G g|`. -/
theorem two_mul_le_card_centralizer [Finite G] (g h : G) (hc : Commute h g)
    (hn : ∀ m < orderOf g, h ≠ g ^ m) : 2 * orderOf g ≤ Nat.card (Subgroup.centralizer {g}) := by
  classical
  have hle : Subgroup.zpowers g ≤ Subgroup.centralizer {g} := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    rintro _ rfl; rfl
  have hh : h ∈ Subgroup.centralizer {g} := by
    rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; exact hc.symm.eq
  have hnot : h ∉ Subgroup.zpowers g := by
    intro hm
    rw [mem_zpowers_iff_mem_range_orderOf] at hm
    obtain ⟨m, hmr, hmh⟩ := Finset.mem_image.1 hm
    exact hn m (Finset.mem_range.1 hmr) hmh.symm
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
  rw [Nat.card_zpowers] at hm
  have hpos : 0 < Nat.card (Subgroup.centralizer {g}) := Nat.card_pos
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one, ← Nat.card_zpowers] at hm
    have := Subgroup.eq_of_le_of_card_ge hle hm.le
    exact hnot (this ▸ hh)
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have : 2 ≤ m := by omega
  rw [hm, mul_comm 2]
  exact Nat.mul_le_mul_left _ this

end CFSG.LeanEval.Ore
