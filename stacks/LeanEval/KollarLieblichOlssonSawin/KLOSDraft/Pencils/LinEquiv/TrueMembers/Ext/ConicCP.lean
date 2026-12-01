module

public import Mathlib.Algebra.CharZero.Infinite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicRR

set_option maxSynthPendingDepth 3

/-!
# Picard group of a conic: places of minimal degree

On the function field `F` of a conic, let `δ` be the least residue degree of a place. Using the
degree formula for principal divisors and Riemann's inequality (`conic_riemann_roch`):

* `exists_div_one` (Claim C): for a place `R₀` of degree `δ` and any other place `w₁` there are
  `m ≥ 1` and `g` with divisor `[w₁] - m [R₀]`;
* `conic_places`: there are infinitely many places of degree `δ`, any two of which differ by a
  principal divisor, and every other place is `≡ m·R₀`.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

section CP

variable [CharZero k]

/-- **Claim C.** -/
theorem exists_div_one (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {δ : ℕ}
    (hδ : ∀ w : F → ℤ, NPlace k w → δ ≤ resDeg k w) (hδpos : 0 < δ)
    {R₀ : F → ℤ} (hR₀ : NPlace k R₀) (hR₀δ : resDeg k R₀ = δ) {w₁ : F → ℤ} (hw₁ : NPlace k w₁)
    (hne : w₁ ≠ R₀) :
    ∃ m : ℕ, 1 ≤ m ∧ m * δ = resDeg k w₁ ∧ ∃ g : F, g ≠ 0 ∧ w₁ g = 1 ∧ R₀ g = -(m : ℤ) ∧
      ∀ w : F → ℤ, NPlace k w → w ≠ w₁ → w ≠ R₀ → w g = 0 := by
  classical
  set d := resDeg k w₁ with hd
  set m := d / δ with hm
  have hdδ : δ ≤ d := hδ w₁ hw₁
  have hm1 : 1 ≤ m := Nat.div_pos hdδ hδpos
  let D : Dv F := Finsupp.single w₁ 1 - Finsupp.single R₀ (m : ℤ)
  have hDsupp : ∀ w ∈ D.support, NPlace k w := by
    intro w hw
    have := Finsupp.support_sub hw
    rcases Finset.mem_union.1 this with h | h
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      rw [this]; exact hw₁
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      rw [this]; exact hR₀
  have hmod : ((d % δ : ℕ) : ℤ) + δ * m = d := by
    exact_mod_cast Nat.mod_add_div d δ
  have hDdeg : Dv.deg k D = ((d % δ : ℕ) : ℤ) := by
    simp only [D, Dv.deg_sub, Dv.deg_single, hR₀δ]
    linarith
  obtain ⟨s, hscard, hsli, hsL⟩ :=
    conic_riemann_roch hconic h1 hk D hDsupp (by rw [hDdeg]; positivity)
  obtain ⟨g, hgs⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have hg0 : g ≠ 0 := hsli.ne_zero (Finset.mem_coe.2 hgs)
  have hgL : ∀ w : F → ℤ, NPlace k w → 0 ≤ w g + D w := by
    rcases hsL g hgs with h | h
    · exact absurd h hg0
    · exact h
  let E : Dv F := pdiv hconic h1 hk g hg0 + D
  have hEsupp : ∀ w ∈ E.support, NPlace k w := by
    intro w hw
    rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
    · exact pdiv_support hconic h1 hk g hg0 h
    · exact hDsupp w h
  have hE : ∀ w : F → ℤ, NPlace k w → E w = w g + D w := by
    intro w hw
    simp only [E, Finsupp.add_apply, pdiv_of_nplace hconic h1 hk g hg0 hw]
  have hEnn : ∀ w : F → ℤ, NPlace k w → 0 ≤ E w := by
    intro w hw; rw [hE w hw]; exact hgL w hw
  have hEdeg : Dv.deg k E = ((d % δ : ℕ) : ℤ) := by
    simp only [E, Dv.deg_add, pdiv_deg hconic h1 hk g hg0, hDdeg, zero_add]
  have hEzero : ∀ w : F → ℤ, NPlace k w → w g + D w = 0 := by
    intro P hP
    by_contra hnz
    have hE1 : 1 ≤ E P := by
      have := hEnn P hP
      rw [hE P hP] at this ⊢
      omega
    have h2 := resDeg_le_deg_of_effective hconic h1 hk hEnn hEsupp hP hE1
    rw [hEdeg] at h2
    have h3 := hδ P hP
    have h4 : d % δ < δ := Nat.mod_lt _ hδpos
    have : ((resDeg k P : ℕ) : ℤ) ≤ ((d % δ : ℕ) : ℤ) := h2
    omega
  have hmδ : m * δ = d := by
    have hE0 : E = 0 := by
      ext w
      by_cases hw : NPlace k w
      · have := hEzero w hw; rw [hE w hw]; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · by_contra hne
        exact hw (hEsupp w (Finsupp.mem_support_iff.2 hne))
    rw [hE0] at hEdeg
    simp [Dv.deg] at hEdeg
    have : d % δ = 0 := by omega
    have h3 := Nat.mod_add_div d δ
    rw [this] at h3
    nlinarith
  have hDw₁ : D w₁ = 1 := by
    simp [D, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
  have hDR₀ : D R₀ = -(m : ℤ) := by
    simp [D, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
  have hDw : ∀ w : F → ℤ, w ≠ w₁ → w ≠ R₀ → D w = 0 := by
    intro w h1' h2'
    simp [D, Finsupp.single_eq_of_ne h1', Finsupp.single_eq_of_ne h2']
  have hinv : ∀ w : F → ℤ, NPlace k w → w g⁻¹ = -w g := fun w hw => hw.1.inv hg0
  refine ⟨m, hm1, hmδ, g⁻¹, inv_ne_zero hg0, ?_, ?_, ?_⟩
  · rw [hinv w₁ hw₁]; have := hEzero w₁ hw₁; rw [hDw₁] at this; omega
  · rw [hinv R₀ hR₀]; have := hEzero R₀ hR₀; rw [hDR₀] at this; omega
  · intro w hw hw1 hw2
    rw [hinv w hw]; have := hEzero w hw; rw [hDw w hw1 hw2] at this; omega


/-- `min (w x) (w y) ≤ w (x - y)`. -/
theorem ord_sub_ge {w : F → ℤ} (hw : IsOrd k w) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x - y ≠ 0) : min (w x) (w y) ≤ w (x - y) := by
  have := hw.add hx (neg_ne_zero.2 hy) (by rwa [← sub_eq_add_neg])
  rwa [hw.neg hy, ← sub_eq_add_neg] at this

/-- A function with only nonnegative orders at places has all orders `0`. -/
theorem ord_eq_zero_of_nonneg (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {g : F} (hg0 : g ≠ 0)
    (hnn : ∀ w : F → ℤ, NPlace k w → 0 ≤ w g) : ∀ w : F → ℤ, NPlace k w → w g = 0 := by
  classical
  intro P hP
  by_contra hne
  have hE1 : 1 ≤ pdiv hconic h1 hk g hg0 P := by
    rw [pdiv_of_nplace hconic h1 hk g hg0 hP]; have := hnn P hP; omega
  have h2 := resDeg_le_deg_of_effective hconic h1 hk (E := pdiv hconic h1 hk g hg0)
    (fun w hw => by rw [pdiv_of_nplace hconic h1 hk g hg0 hw]; exact hnn w hw)
    (fun w hw => pdiv_support hconic h1 hk g hg0 hw) hP hE1
  rw [pdiv_deg hconic h1 hk g hg0] at h2
  have := resDeg_pos hconic h1 hk hP
  omega

/-- **Claim D.** There are infinitely many places of minimal degree. -/
theorem infinite_min_places (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {δ : ℕ}
    (hδ : ∀ w : F → ℤ, NPlace k w → δ ≤ resDeg k w) (hδpos : 0 < δ)
    {R₀ : F → ℤ} (hR₀ : NPlace k R₀) (hR₀δ : resDeg k R₀ = δ) :
    {w : F → ℤ | NPlace k w ∧ resDeg k w = δ}.Infinite := by
  classical
  let D : Dv F := Finsupp.single R₀ 1
  have hDsupp : ∀ w ∈ D.support, NPlace k w := by
    intro w hw
    have := Finsupp.support_single_subset hw
    rw [Finset.mem_singleton] at this
    rw [this]; exact hR₀
  have hDdeg : Dv.deg k D = δ := by simp [D, Dv.deg_single, hR₀δ]
  obtain ⟨s, hscard, hsli, hsL⟩ :=
    conic_riemann_roch hconic h1 hk D hDsupp (by rw [hDdeg]; positivity)
  rw [hDdeg] at hscard
  simp only [Int.toNat_natCast] at hscard
  -- a nonconstant element of `L(D)`
  obtain ⟨g, hgs, hgnc⟩ : ∃ g ∈ s, g ∉ Set.range (algebraMap k F) := by
    by_contra hcon
    push Not at hcon
    have hsub : Submodule.span k (s : Set F) ≤ LinearMap.range (Algebra.linearMap k F) := by
      rw [Submodule.span_le]
      intro g hg
      exact hcon g hg
    have h1' := Submodule.finrank_mono hsub
    have h2' : Module.finrank k (LinearMap.range (Algebra.linearMap k F)) ≤ 1 := by
      have := LinearMap.finrank_range_le (Algebra.linearMap k F)
      simpa using this
    rw [finrank_span_finset_eq_card hsli] at h1'
    omega
  have hg0 : g ≠ 0 := fun h => hgnc ⟨0, by simp [h]⟩
  have hgL : ∀ w : F → ℤ, NPlace k w → 0 ≤ w g + D w := by
    rcases hsL g hgs with h | h
    · exact absurd h hg0
    · exact h
  have hDw : ∀ w : F → ℤ, w ≠ R₀ → D w = 0 := fun w hw =>
    Finsupp.single_eq_of_ne hw
  have hDR : D R₀ = 1 := Finsupp.single_eq_same
  -- `g` has a pole at `R₀`
  have hpole : R₀ g = -1 := by
    have hge : -1 ≤ R₀ g := by have := hgL R₀ hR₀; rw [hDR] at this; omega
    by_contra hne
    have hnn : ∀ w : F → ℤ, NPlace k w → 0 ≤ w g := by
      intro w hw
      by_cases hwR : w = R₀
      · rw [hwR]; omega
      · have := hgL w hw; rw [hDw w hwR] at this; omega
    exact hgnc (const_of_units hconic h1 hk (ord_eq_zero_of_nonneg hconic h1 hk hg0 hnn))
  -- the places `P_c`
  have hgc0 : ∀ c : k, g - algebraMap k F c ≠ 0 := fun c h =>
    hgnc ⟨c, (sub_eq_zero.1 h).symm⟩
  have hcw : ∀ (w : F → ℤ), NPlace k w → ∀ c : k, 0 ≤ w (algebraMap k F c) ∨ algebraMap k F c = 0 := by
    intro w hw c
    by_cases hc : c = 0
    · right; simp [hc]
    · left; rw [hw.1.const c hc]
  have hcL : ∀ c : k, ∀ w : F → ℤ, NPlace k w → 0 ≤ w (g - algebraMap k F c) + D w := by
    intro c w hw
    by_cases hc : c = 0
    · simpa [hc] using hgL w hw
    have hc0 : algebraMap k F c ≠ 0 := by simpa using hc
    have hwc : w (algebraMap k F c) = 0 := hw.1.const c hc
    have := ord_sub_ge hw.1 hg0 hc0 (hgc0 c)
    rw [hwc] at this
    by_cases hwR : w = R₀
    · rw [hwR] at this ⊢
      have h2 : -1 ≤ R₀ g := by have := hgL R₀ hR₀; rw [hDR] at this; omega
      rw [hDR]; have := min_le_left (R₀ g) 0; omega
    · have h2 := hgL w hw
      rw [hDw w hwR] at h2 ⊢
      have := le_min h2 (le_refl 0)
      omega
  have hpoleC : ∀ c : k, R₀ (g - algebraMap k F c) = -1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc, hpole]
    have hc0 : algebraMap k F c ≠ 0 := by simpa using hc
    have := hR₀.1.sub_of_lt hg0 hc0 (by rw [hpole, hR₀.1.const c hc]; omega)
    rw [this.2, hpole]
  have hex : ∀ c : k, ∃ P : F → ℤ, NPlace k P ∧ resDeg k P = δ ∧ 1 ≤ P (g - algebraMap k F c) := by
    intro c
    let E : Dv F := pdiv hconic h1 hk (g - algebraMap k F c) (hgc0 c) + D
    have hEsupp : ∀ w ∈ E.support, NPlace k w := by
      intro w hw
      rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
      · exact pdiv_support hconic h1 hk _ _ h
      · exact hDsupp w h
    have hE : ∀ w : F → ℤ, NPlace k w → E w = w (g - algebraMap k F c) + D w := by
      intro w hw
      simp only [E, Finsupp.add_apply, pdiv_of_nplace hconic h1 hk _ (hgc0 c) hw]
    have hEnn : ∀ w : F → ℤ, NPlace k w → 0 ≤ E w := by
      intro w hw; rw [hE w hw]; exact hcL c w hw
    have hEdeg : Dv.deg k E = δ := by
      simp only [E, Dv.deg_add, pdiv_deg hconic h1 hk _ (hgc0 c), hDdeg, zero_add]
    obtain ⟨P, hP, hEP⟩ : ∃ P : F → ℤ, NPlace k P ∧ 1 ≤ E P := by
      by_contra hcon
      push Not at hcon
      have hE0 : E = 0 := by
        ext w
        by_cases hw : NPlace k w
        · have := hEnn w hw; have := hcon w hw; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · by_contra hne
          exact hw (hEsupp w (Finsupp.mem_support_iff.2 hne))
      rw [hE0] at hEdeg
      simp [Dv.deg] at hEdeg
      omega
    have hle := resDeg_le_deg_of_effective hconic h1 hk hEnn hEsupp hP hEP
    rw [hEdeg] at hle
    have hge := hδ P hP
    have hPR : P ≠ R₀ := by
      rintro rfl
      rw [hE P hP, hpoleC c, hDR] at hEP
      omega
    rw [hE P hP, hDw P hPR] at hEP
    exact ⟨P, hP, by omega, by omega⟩
  choose P hPn hPd hPo using hex
  have hinj : Function.Injective P := by
    intro c c' hcc
    by_contra hne
    have h1' := hPo c
    have h2' := hPo c'
    rw [hcc] at h1'
    have hsub : (g - algebraMap k F c) - (g - algebraMap k F c') = algebraMap k F (c' - c) := by
      simp only [map_sub]; ring
    have hne0 : algebraMap k F (c' - c) ≠ 0 := by
      simpa [sub_eq_zero, Ne.symm hne] using sub_ne_zero.2 (Ne.symm hne)
    have h3 := ord_sub_ge (hPn c').1 (hgc0 c) (hgc0 c') (by rw [hsub]; exact hne0)
    rw [hsub, (hPn c').1.const _ (by simpa [sub_eq_zero] using sub_ne_zero.2 (Ne.symm hne))] at h3
    have := le_min h1' h2'
    omega
  exact Set.infinite_of_injective_forall_mem hinj fun c => ⟨hPn c, hPd c⟩


/-- **Picard group of a conic (intrinsic form).** There is an infinite set `𝒮` of normalized
places (those of least degree `δ`) such that two of them differ by a principal divisor, and every
other place `w₁` is `~ m·R₀` for `R₀ ∈ 𝒮` and some `m ≥ 1`. -/
theorem conic_places (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) :
    ∃ 𝒮 : Set (F → ℤ), 𝒮.Infinite ∧ (∀ u ∈ 𝒮, NPlace k u) ∧
      (∀ u ∈ 𝒮, ∀ u₀ ∈ 𝒮, u ≠ u₀ → ∃ g : F, g ≠ 0 ∧ Transcendental k g ∧ u g = 1 ∧
        u₀ g = -1 ∧ ∀ w : F → ℤ, NPlace k w → w ≠ u → w ≠ u₀ → w g = 0) ∧
      (∀ u₀ ∈ 𝒮, ∀ w₁ : F → ℤ, NPlace k w₁ → w₁ ≠ u₀ →
        ∃ m : ℕ, 1 ≤ m ∧ ∃ g : F, g ≠ 0 ∧ w₁ g = 1 ∧ u₀ g = -(m : ℤ) ∧
          ∀ w : F → ℤ, NPlace k w → w ≠ w₁ → w ≠ u₀ → w g = 0) := by
  obtain ⟨δ, hδpos, ⟨R₀, hR₀, hR₀δ⟩, hδ⟩ := exists_min_deg hconic h1 hk
  refine ⟨{w | NPlace k w ∧ resDeg k w = δ}, infinite_min_places hconic h1 hk hδ hδpos hR₀ hR₀δ,
    fun u hu => hu.1, ?_, ?_⟩
  · intro u hu u₀ hu₀ hne
    obtain ⟨m, hm1, hmδ, g, hg0, hug, hu₀g, hrest⟩ :=
      exists_div_one hconic h1 hk hδ hδpos hu₀.1 hu₀.2 hu.1 hne
    have hm : m = 1 := by
      rw [hu.2] at hmδ
      nlinarith
    subst hm
    exact ⟨g, hg0, transcendental_of_ord_ne_zero hu.1.1 hg0 (by rw [hug]; omega), hug,
      by simpa using hu₀g, hrest⟩
  · intro u₀ hu₀ w₁ hw₁ hne
    obtain ⟨m, hm1, -, g, hg0, hug, hu₀g, hrest⟩ :=
      exists_div_one hconic h1 hk hδ hδpos hu₀.1 hu₀.2 hw₁ hne
    exact ⟨m, hm1, g, hg0, hug, hu₀g, hrest⟩

end CP

end KLOS.ConicExt

end
