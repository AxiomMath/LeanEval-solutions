module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicRRBasic

set_option maxSynthPendingDepth 3

/-!
# Riemann's inequality for a conic (genus 0): `ℓ(D) ≥ deg D + 1`

Proof: `A` = pole divisor of `x` has degree `n = [F : k(x)] ≤ 2`, and `L(N A)` contains `N n + 1`
independent elements (`xⁱ`, `xⁱ y`). For a divisor `D` of degree `d ≥ 0` choose a function `g` with
`D + div g ≤ N A` and use `ℓ(N A - B) ≥ ℓ(N A) - deg B` (evaluation lemma).
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

section ZDiv

variable [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
  (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))

open Classical in
/-- The zero divisor of a transcendental function. -/
def zdiv (g : F) (hg : Transcendental k g) : Dv F :=
  Finsupp.ofSupportFinite (fun w => if NPlace k w ∧ 0 < w g then w g else 0)
    ((zero_degree hconic h1 hk hg).2.1.subset fun w hw => by
      simp only [Function.mem_support] at hw
      by_cases h : NPlace k w ∧ 0 < w g
      · exact h
      · exact absurd (by simp [h]) hw)

open Classical in
theorem zdiv_apply (g : F) (hg : Transcendental k g) (w : F → ℤ) :
    zdiv hconic h1 hk g hg w = if NPlace k w ∧ 0 < w g then w g else 0 := rfl

open Classical in
theorem zdiv_deg (g : F) (hg : Transcendental k g) :
    Dv.deg k (zdiv hconic h1 hk g hg) = Module.finrank (IntermediateField.adjoin k {g}) F := by
  obtain ⟨-, hfin, hsum⟩ := zero_degree hconic h1 hk hg
  rw [← hsum]
  unfold Dv.deg
  rw [Finsupp.sum]
  rw [finsum_eq_sum_of_support_subset (s := (zdiv hconic h1 hk g hg).support)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hwmem : NPlace k w ∧ 0 < w g := by
      by_contra hn
      simp [zdiv_apply, hn] at hw
    simp [zdiv_apply, hwmem]
  · intro w hw
    simp only [Function.mem_support] at hw
    rw [finsum_eq_if] at hw
    by_cases hn : NPlace k w ∧ 0 < w g
    · rw [if_pos hn] at hw
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, zdiv_apply, if_pos hn]
      exact left_ne_zero_of_mul hw
    · rw [if_neg hn] at hw
      exact absurd rfl hw

theorem zdiv_support (g : F) (hg : Transcendental k g) {w : F → ℤ}
    (hw : w ∈ (zdiv hconic h1 hk g hg).support) : NPlace k w := by
  classical
  by_contra hn
  rw [Finsupp.mem_support_iff, zdiv_apply, if_neg (fun h => hn h.1)] at hw
  exact hw rfl

end ZDiv


section Data

variable {a b : k} {x y : F} (ha : a ≠ 0) (hb : b ≠ 0) (hx : Transcendental k x)
  (hrel : algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1)
include ha hb hx hrel

theorem x_ne_zero' : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem y_ne_zero' : y ≠ 0 := by
  intro h0
  rw [h0] at hrel
  apply hx
  refine ⟨Polynomial.C a * Polynomial.X ^ 2 - 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_one] at this
    exact ha this
  · simpa [sub_eq_zero] using hrel

theorem ord_y {w : F → ℤ} (hw : NPlace k w) :
    (w x < 0 → w y = w x) ∧ (0 ≤ w x → 0 ≤ w y) := by
  have hx0 := x_ne_zero' ha hb hx hrel
  have hy0 := y_ne_zero' ha hb hx hrel
  have haK : algebraMap k F a ≠ 0 := by simpa using ha
  have hbK : algebraMap k F b ≠ 0 := by simpa using hb
  have hax : algebraMap k F a * x ^ 2 ≠ 0 := mul_ne_zero haK (pow_ne_zero _ hx0)
  have hby : algebraMap k F b * y ^ 2 ≠ 0 := mul_ne_zero hbK (pow_ne_zero _ hy0)
  have hwax : w (algebraMap k F a * x ^ 2) = 2 * w x := by
    rw [hw.1.mul haK (pow_ne_zero _ hx0), hw.1.const a ha, hw.1.pow hx0]; push_cast; ring
  have hwby : w (algebraMap k F b * y ^ 2) = 2 * w y := by
    rw [hw.1.mul hbK (pow_ne_zero _ hy0), hw.1.const b hb, hw.1.pow hy0]; push_cast; ring
  have e : algebraMap k F b * y ^ 2 = -(algebraMap k F a * x ^ 2 - 1) := by
    linear_combination hrel
  constructor
  · intro hneg
    have hlt : w (algebraMap k F a * x ^ 2) < w 1 := by rw [hwax, hw.1.one]; omega
    have := hw.1.sub_of_lt hax one_ne_zero hlt
    have h2 : w (algebraMap k F b * y ^ 2) = 2 * w x := by
      rw [e, hw.1.neg this.1, this.2, hwax]
    omega
  · intro hnn
    have hsub : algebraMap k F a * x ^ 2 - 1 ≠ 0 := by
      intro h; apply hby; rw [e, h]; simp
    have hm := hw.1.add hax (neg_ne_zero.2 (one_ne_zero (α := F))) (by rwa [← sub_eq_add_neg])
    rw [hw.1.neg one_ne_zero, hw.1.one, ← sub_eq_add_neg] at hm
    have hge : 0 ≤ w (algebraMap k F a * x ^ 2 - 1) := by
      have : 0 ≤ w (algebraMap k F a * x ^ 2) := by rw [hwax]; omega
      exact le_trans (le_min this le_rfl) hm
    have : 0 ≤ w (algebraMap k F b * y ^ 2) := by
      rw [e, hw.1.neg hsub]; exact hge
    omega

end Data


section R1

variable [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
  (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
  {a b : k} {x y : F} (ha : a ≠ 0) (hb : b ≠ 0) (hx : Transcendental k x)
  (hrel : algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1)

theorem transcendental_inv' {g : F} (hg : Transcendental k g) : Transcendental k g⁻¹ :=
  fun h => hg (by simpa using h.inv)

/-- The pole divisor of `x`. -/
def poleDiv (hx : Transcendental k x) : Dv F :=
  zdiv hconic h1 hk x⁻¹ (transcendental_inv' hx)

include ha hb hx hrel in
theorem poleDiv_apply_neg {w : F → ℤ} (hw : NPlace k w) (hneg : w x < 0) :
    poleDiv hconic h1 hk hx w = -w x := by
  classical
  have hx0 := x_ne_zero' ha hb hx hrel
  have : w x⁻¹ = -w x := hw.1.inv hx0
  unfold poleDiv
  rw [zdiv_apply, if_pos ⟨hw, by omega⟩, this]

include ha hb hx hrel in
theorem poleDiv_apply_nonneg {w : F → ℤ} (hw : NPlace k w) (hnn : 0 ≤ w x) :
    poleDiv hconic h1 hk hx w = 0 := by
  classical
  have hx0 := x_ne_zero' ha hb hx hrel
  have : w x⁻¹ = -w x := hw.1.inv hx0
  unfold poleDiv
  rw [zdiv_apply, if_neg (fun h => by have := h.2; omega)]

include ha hb hx hrel in
theorem x_pow_mem (N i : ℕ) (hi : i ≤ N) :
    x ^ i ∈ Lset k ((N : ℤ) • poleDiv hconic h1 hk hx) := by
  right
  intro w hw
  have hx0 := x_ne_zero' ha hb hx hrel
  rw [Finsupp.smul_apply, smul_eq_mul, hw.1.pow hx0]
  by_cases hneg : w x < 0
  · rw [poleDiv_apply_neg hconic h1 hk ha hb hx hrel hw hneg]
    have : (i : ℤ) ≤ N := by exact_mod_cast hi
    nlinarith
  · rw [poleDiv_apply_nonneg hconic h1 hk ha hb hx hrel hw (not_lt.1 hneg)]
    have : (0 : ℤ) ≤ i := by positivity
    nlinarith [not_lt.1 hneg]

include ha hb hx hrel in
theorem x_pow_mul_y_mem (N i : ℕ) (hi : i + 1 ≤ N) :
    x ^ i * y ∈ Lset k ((N : ℤ) • poleDiv hconic h1 hk hx) := by
  right
  intro w hw
  have hx0 := x_ne_zero' ha hb hx hrel
  have hy0 := y_ne_zero' ha hb hx hrel
  rw [Finsupp.smul_apply, smul_eq_mul, hw.1.mul (pow_ne_zero _ hx0) hy0, hw.1.pow hx0]
  obtain ⟨hy1, hy2⟩ := ord_y ha hb hx hrel hw
  by_cases hneg : w x < 0
  · rw [poleDiv_apply_neg hconic h1 hk ha hb hx hrel hw hneg, hy1 hneg]
    have : (i : ℤ) + 1 ≤ N := by exact_mod_cast hi
    nlinarith
  · rw [poleDiv_apply_nonneg hconic h1 hk ha hb hx hrel hw (not_lt.1 hneg)]
    have h2 := hy2 (not_lt.1 hneg)
    have : (0 : ℤ) ≤ i := by positivity
    nlinarith [not_lt.1 hneg]

end R1


section Fam

theorem coeffs_zero_of_sum_eq_zero {M : ℕ} {c : Fin M → k}
    (h : (∑ i : Fin M, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0) (i : Fin M) :
    c i = 0 := by
  classical
  have h2 := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at h2
  simpa [Fin.val_inj] using h2

variable {x y : F} (hx : Transcendental k x)
include hx

theorem linearIndependent_x_pow (N : ℕ) : LinearIndependent k (fun i : Fin (N + 1) => x ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hinj := transcendental_iff_injective.1 hx
  have hP : Polynomial.aeval x (∑ i : Fin (N + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = 0 := by
    simpa [map_sum, Algebra.smul_def] using hc
  exact coeffs_zero_of_sum_eq_zero (hinj (by rw [hP, map_zero])) i

theorem linearIndependent_x_pow_y (hy : y ∉ IntermediateField.adjoin k {x}) (N : ℕ) :
    LinearIndependent k (Sum.elim (fun i : Fin (N + 1) => x ^ (i : ℕ))
      (fun j : Fin N => x ^ (j : ℕ) * y)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinj := transcendental_iff_injective.1 hx
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  set p : Polynomial k := ∑ i : Fin (N + 1), Polynomial.C (c (Sum.inl i)) * Polynomial.X ^ (i : ℕ)
    with hp
  set q : Polynomial k := ∑ j : Fin N, Polynomial.C (c (Sum.inr j)) * Polynomial.X ^ (j : ℕ)
    with hq
  have hpx : Polynomial.aeval x p = ∑ i : Fin (N + 1), c (Sum.inl i) • x ^ (i : ℕ) := by
    simp [hp, map_sum, Algebra.smul_def]
  have hqx : Polynomial.aeval x q * y = ∑ j : Fin N, c (Sum.inr j) • (x ^ (j : ℕ) * y) := by
    simp [hq, map_sum, Algebra.smul_def, Finset.sum_mul, mul_assoc]
  have hsum : Polynomial.aeval x p + Polynomial.aeval x q * y = 0 := by
    rw [hpx, hqx]; exact hc
  have hmemK : ∀ r : Polynomial k, Polynomial.aeval x r ∈ IntermediateField.adjoin k {x} := fun r =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k x)
  have hq0 : Polynomial.aeval x q = 0 := by
    by_contra hne
    apply hy
    have : y = -(Polynomial.aeval x p) / Polynomial.aeval x q := by
      field_simp
      linear_combination hsum
    rw [this]
    exact div_mem (neg_mem (hmemK p)) (hmemK q)
  have hq00 : q = 0 := hinj (by rw [hq0, map_zero])
  have hp0 : Polynomial.aeval x p = 0 := by rw [hq0, zero_mul, add_zero] at hsum; exact hsum
  have hp00 : p = 0 := hinj (by rw [hp0, map_zero])
  rintro (i | j)
  · exact coeffs_zero_of_sum_eq_zero hp00 i
  · exact coeffs_zero_of_sum_eq_zero hq00 j

end Fam


section Rank

variable {a b : k} {x y : F}

theorem adjoin_y_eq_top (hadj : IntermediateField.adjoin k {x, y} = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin k {x}) {y} = ⊤ := by
  have h := IntermediateField.adjoin_eq_top_of_adjoin_eq_top k (E := IntermediateField.adjoin k {x}) hadj
  rw [eq_top_iff] at h ⊢
  refine h.trans (IntermediateField.adjoin_le_iff.2 ?_)
  rintro z (rfl | rfl)
  · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (IntermediateField.adjoin k {z}) {y})
      (⟨z, IntermediateField.mem_adjoin_simple_self k z⟩ : IntermediateField.adjoin k {z})
  · exact IntermediateField.mem_adjoin_simple_self _ _

theorem finrank_le_two (hb : b ≠ 0)
    (hrel : algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1)
    (hadj : IntermediateField.adjoin k {x, y} = ⊤) :
    Module.finrank (IntermediateField.adjoin k {x}) F ≤ 2 := by
  classical
  set K0 := IntermediateField.adjoin k {x} with hK0
  have hxK : x ∈ K0 := IntermediateField.mem_adjoin_simple_self k x
  have hbK : algebraMap k F b ≠ 0 := by simpa using hb
  have hc : (1 - algebraMap k F a * x ^ 2) / algebraMap k F b ∈ K0 :=
    div_mem (sub_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem hxK 2))) (IntermediateField.algebraMap_mem _ _)
  set c : K0 := ⟨_, hc⟩ with hcdef
  have hy2 : y ^ 2 = (c : F) := by
    simp only [hcdef]
    field_simp
    linear_combination hrel
  have hroot : Polynomial.aeval y (Polynomial.X ^ 2 - Polynomial.C c : Polynomial K0) = 0 := by
    simp [hy2]
  have hint : IsIntegral K0 y := ⟨_, Polynomial.monic_X_pow_sub_C c (by norm_num), hroot⟩
  have htop := adjoin_y_eq_top hadj
  have h1 : Module.finrank K0 F = Module.finrank K0 (IntermediateField.adjoin K0 {y}) := by
    rw [htop]; exact (IntermediateField.finrank_top' (F := K0) (E := F)).symm
  rw [h1, IntermediateField.adjoin.finrank hint]
  have := minpoly.min K0 y (Polynomial.monic_X_pow_sub_C c (by norm_num)) hroot
  have h3 := Polynomial.natDegree_le_natDegree this
  simpa using h3

theorem finrank_le_one (hadj : IntermediateField.adjoin k {x, y} = ⊤)
    (hy : y ∈ IntermediateField.adjoin k {x}) :
    Module.finrank (IntermediateField.adjoin k {x}) F ≤ 1 := by
  set K0 := IntermediateField.adjoin k {x} with hK0
  have htop := adjoin_y_eq_top hadj
  have hbot : IntermediateField.adjoin K0 {y} = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff]
    exact ⟨⟨y, hy⟩, rfl⟩
  have h1 : Module.finrank K0 F = Module.finrank K0 (IntermediateField.adjoin K0 {y}) := by
    rw [htop]; exact (IntermediateField.finrank_top' (F := K0) (E := F)).symm
  rw [h1, hbot]
  exact le_of_eq IntermediateField.finrank_bot

end Rank


theorem hasIndep_of_family {D : Dv F} {ι : Type*} [Fintype ι] {f : ι → F}
    (hli : LinearIndependent k f) (hmem : ∀ i, f i ∈ Lset k D) :
    HasIndep k D (Fintype.card ι) := by
  classical
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hli.injective, Finset.card_univ]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hli.linearIndepOn_id
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact hmem i

section R1b

variable [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
  (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
  {a b : k} {x y : F} (ha : a ≠ 0) (hb : b ≠ 0) (hx : Transcendental k x)
  (hrel : algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1)
  (hadj : IntermediateField.adjoin k {x, y} = ⊤)

include ha hb hx hrel hadj in
/-- `ℓ(N A) ≥ N n + 1` for the pole divisor `A` of `x` of degree `n = [F : k(x)]`. -/
theorem hasIndep_pole_multiple (N : ℕ) :
    HasIndep k ((N : ℤ) • poleDiv hconic h1 hk hx)
      (N * Module.finrank (IntermediateField.adjoin k {x}) F + 1) := by
  by_cases hy : y ∈ IntermediateField.adjoin k {x}
  · have hn := finrank_le_one hadj hy
    have h := hasIndep_of_family (D := (N : ℤ) • poleDiv hconic h1 hk hx)
      (linearIndependent_x_pow hx N)
      (fun i => x_pow_mem hconic h1 hk ha hb hx hrel N i (by omega))
    simp only [Fintype.card_fin] at h
    exact h.mono_dim (by nlinarith)
  · have hn := finrank_le_two hb hrel hadj
    have h := hasIndep_of_family (D := (N : ℤ) • poleDiv hconic h1 hk hx)
      (linearIndependent_x_pow_y hx hy N)
      (by
        rintro (i | j)
        · exact x_pow_mem hconic h1 hk ha hb hx hrel N i (by omega)
        · exact x_pow_mul_y_mem hconic h1 hk ha hb hx hrel N j (by omega))
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    exact h.mono_dim (by nlinarith)

end R1b


section Assembly

theorem Dv.deg_smul (c : ℤ) (D : Dv F) : Dv.deg k (c • D) = c * Dv.deg k D := by
  unfold Dv.deg
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_assoc]

/-- The positive part of a divisor. -/
def posPart (D : Dv F) : Dv F := Finsupp.mapRange (fun n : ℤ => max n 0) (by simp) D

theorem posPart_apply (D : Dv F) (w : F → ℤ) : posPart D w = max (D w) 0 := by
  simp [posPart]

theorem posPart_support {D : Dv F} {w : F → ℤ} (hw : w ∈ (posPart D).support) :
    w ∈ D.support ∧ 0 < D w := by
  rw [Finsupp.mem_support_iff, posPart_apply] at hw
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h; apply hw; rw [h]; simp
  · by_contra hn; apply hw; rw [max_eq_right (by omega)]

end Assembly


section Final

variable [CharZero k]

/-- **Riemann's inequality for a conic** (genus `0`): `ℓ(D) ≥ deg D + 1` for `deg D ≥ 0`. -/
theorem conic_riemann_roch (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (D : Dv F)
    (hD : ∀ w ∈ D.support, NPlace k w) (hdeg : 0 ≤ Dv.deg k D) :
    ∃ s : Finset F, s.card = (Dv.deg k D).toNat + 1 ∧ LinearIndepOn k id (s : Set F) ∧
      ∀ g ∈ s, g ∈ Lset k D := by
  classical
  have hc := hconic
  obtain ⟨a, b, x, y, ha, hb, hx, hrel, hadj⟩ := hc
  set A := poleDiv hconic h1 hk hx with hA
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hAsupp : ∀ w ∈ A.support, NPlace k w := fun w hw =>
    zdiv_support hconic h1 hk x⁻¹ (transcendental_inv' hx) hw
  have hAdeg : Dv.deg k A = n := by
    rw [hA, poleDiv, zdiv_deg, adjoin_inv_eq]
  have hnpos : 0 < n := by
    obtain ⟨hfd, -, -⟩ := zero_degree hconic h1 hk hx
    exact Module.finrank_pos
  -- positive part of `D`
  set Dp := posPart D with hDp
  have hDpsupp : ∀ w ∈ Dp.support, NPlace k w ∧ 0 < Dp w := by
    intro w hw
    have := posPart_support hw
    refine ⟨hD w this.1, ?_⟩
    rw [hDp, posPart_apply]; omega
  have he := Dv.deg_nonneg (k := k) (B := Dp) (fun w hw => (hDpsupp w hw).2)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Dv.deg k Dp).toNat := ⟨_, rfl⟩
  -- a nonzero function in `L(N A - Dp)`
  have hR1 : HasIndep k ((N : ℤ) • A) (N * n + 1) :=
    hasIndep_pole_multiple hconic h1 hk ha hb hx hrel hadj N
  have hR2 := hasIndep_sub_eff hconic h1 hk Dp hDpsupp hR1
  obtain ⟨s0, hs0card, hs0li, hs0L⟩ := hR2
  have hs0ne : s0.Nonempty := by
    rw [← Finset.card_pos, hs0card]
    have : N ≤ N * n := Nat.le_mul_of_pos_right _ hnpos
    rw [← hN]
    omega
  obtain ⟨h, hh⟩ := hs0ne
  have hh0 : h ≠ 0 := hs0li.ne_zero (Finset.mem_coe.2 hh)
  have hhL : ∀ w : F → ℤ, NPlace k w → 0 ≤ w h + (((N : ℤ) • A) - Dp) w := by
    rcases hs0L h hh with h0 | h0
    · exact absurd h0 hh0
    · exact h0
  set g := h⁻¹ with hg
  have hg0 : g ≠ 0 := inv_ne_zero hh0
  set P := pdiv hconic h1 hk g hg0 with hP
  set D' := D + P with hD'
  have hD'le : ∀ w : F → ℤ, NPlace k w → D' w ≤ ((N : ℤ) • A) w := by
    intro w hw
    have h1' := hhL w hw
    have hgw : w g = -w h := hw.1.inv hh0
    have hPw : P w = w g := pdiv_of_nplace hconic h1 hk g hg0 hw
    have hDpw : D w ≤ Dp w := by rw [hDp, posPart_apply]; exact le_max_left _ _
    simp only [hD', Finsupp.add_apply, hPw, hgw, Finsupp.sub_apply] at h1' ⊢
    omega
  -- the effective divisor `B = N A - D'`
  set B : Dv F := ((N : ℤ) • A) - D' with hB
  have hBsupp' : ∀ w ∈ B.support, NPlace k w := by
    intro w hw
    rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h | h
    · exact hAsupp w (Finsupp.support_smul h)
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact hD w h
      · exact pdiv_support hconic h1 hk g hg0 h
  have hBnn : ∀ w : F → ℤ, NPlace k w → 0 ≤ B w := by
    intro w hw
    have := hD'le w hw
    simp only [hB, Finsupp.sub_apply]
    omega
  have hBsupp : ∀ w ∈ B.support, NPlace k w ∧ 0 < B w := by
    intro w hw
    have hwn := hBsupp' w hw
    have hne : B w ≠ 0 := Finsupp.mem_support_iff.1 hw
    exact ⟨hwn, lt_of_le_of_ne (hBnn w hwn) (Ne.symm hne)⟩
  have hBdeg : Dv.deg k B = (N : ℤ) * n - Dv.deg k D := by
    have hPdeg : Dv.deg k P = 0 := pdiv_deg hconic h1 hk g hg0
    simp only [hB, hD', Dv.deg_sub, Dv.deg_add, Dv.deg_smul, hAdeg, hPdeg]
    ring
  have hBd0 : 0 ≤ Dv.deg k B := Dv.deg_nonneg (fun w hw => (hBsupp w hw).2)
  have hR3 := hasIndep_sub_eff hconic h1 hk B hBsupp hR1
  have e1 : ((N : ℤ) • A) - B = D' := by rw [hB]; exact sub_sub_cancel _ _
  rw [e1] at hR3
  have hcount : N * n + 1 - (Dv.deg k B).toNat = (Dv.deg k D).toNat + 1 := by
    rw [hBdeg] at hBd0 ⊢
    omega
  rw [hcount] at hR3
  obtain ⟨s1, hs1card, hs1li, hs1L⟩ := hR3
  -- transport to `L(D)` by multiplication with `g`
  let m : F →ₗ[k] F := LinearMap.mulRight k g
  have hminj : Function.Injective m := fun u v huv => mul_right_cancel₀ hg0 huv
  refine ⟨s1.image m, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hminj, hs1card]
  · rw [Finset.coe_image]
    exact hs1li.image (by rw [LinearMap.ker_eq_bot.2 hminj]; exact disjoint_bot_right)
  · intro f hf
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
    show u * g ∈ Lset k D
    rcases hs1L u hu with hu0 | hu1
    · left; rw [hu0, zero_mul]
    by_cases hu0 : u = 0
    · left; rw [hu0, zero_mul]
    right
    intro w hw
    have h2 := hu1 w hw
    have hPw : P w = w g := pdiv_of_nplace hconic h1 hk g hg0 hw
    rw [hw.1.mul hu0 hg0]
    simp only [hD', Finsupp.add_apply, hPw] at h2
    omega

end Final

end KLOS.ConicExt

end
