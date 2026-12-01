module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Basic

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: the lattice `⊕ k[u]_{≤ N} w_i`

`t` transcendental, `u = t⁻¹`, `w_i` a `k(t)`-basis of `F` of elements integral over `k[u]`;
`Λ_N = span_k {u^j w_i : j ≤ N}` has dimension `n (N+1)`, consists of functions regular at all
places containing `u`, and `t^{N+δ}·Λ_N` is regular at all places not containing `u`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem adjoin_mem_valuationSubring (V : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ V)
    {s : F} (hs : s ∈ V) {x : F} (hx : x ∈ Algebra.adjoin k {s}) : x ∈ V := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hs
  | algebraMap r => exact hk r
  | add x y _ _ hx hy => exact V.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact V.mul_mem _ _ hx hy

theorem integral_mem_valuationSubring (V : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ V)
    {s : F} (hs : s ∈ V) {x : F} (hx : IsIntegral (Algebra.adjoin k {s}) x) : x ∈ V := by
  have h : ∀ r : Algebra.adjoin k {s}, (r : F) ∈ V.toSubring := fun r =>
    adjoin_mem_valuationSubring V hk hs r.2
  letI : Algebra (Algebra.adjoin k {s}) V :=
    RingHom.toAlgebra ((algebraMap (Algebra.adjoin k {s}) F).codRestrict V.toSubring h)
  haveI : IsScalarTower (Algebra.adjoin k {s}) V F := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  have : IsIntegral V x := hx.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).mp this
  rw [← hy]; exact y.2

open IntermediateField.algebraAdjoinAdjoin in
theorem exists_mul_mem (s w : F) (hw : IsAlgebraic (IntermediateField.adjoin k {s}) w) :
    ∃ p : Polynomial k, Polynomial.aeval s p ≠ 0 ∧ ∀ V : ValuationSubring F,
      (∀ a : k, algebraMap k F a ∈ V) → s ∈ V → Polynomial.aeval s p * w ∈ V := by
  have hwR : IsAlgebraic (Algebra.adjoin k {s}) w :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {s}) (IntermediateField.adjoin k {s}) F).mpr hw
  obtain ⟨y, hy, hint⟩ : ∃ y : Algebra.adjoin k {s}, y ≠ 0 ∧ IsIntegral (Algebra.adjoin k {s}) (y • w) :=
    hwR.exists_integral_multiple
  obtain ⟨p, hp⟩ : (y : F) ∈ (Polynomial.aeval s : Polynomial k →ₐ[k] F).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval k s]; exact y.2
  have hp : Polynomial.aeval s p = (y : F) := hp
  refine ⟨p, ?_, fun V hk hs => ?_⟩
  · rw [hp]; exact fun h => hy (Subtype.ext h)
  · have : Polynomial.aeval s p * w = y • w := by
      rw [hp]; rfl
    rw [this]
    exact integral_mem_valuationSubring V hk hs hint

theorem aeval_mem_valuationSubring (V : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ V)
    {s : F} (hs : s ∈ V) (q : Polynomial k) : Polynomial.aeval s q ∈ V :=
  adjoin_mem_valuationSubring V hk hs (by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, rfl⟩)

theorem exists_pow_mul_mem {t : F} (w : F) (hw : IsAlgebraic (IntermediateField.adjoin k {t}) w) :
    ∃ a : ℕ, ∀ W : ValuationSubring F, IsPl k W → t⁻¹ ∉ W → t ^ a * w ∈ W := by
  obtain ⟨p, hp0, hpV⟩ := exists_mul_mem t w hw
  have hp0' : p ≠ 0 := fun h => hp0 (by simp [h])
  obtain ⟨q, hq, hqX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0' 0
  simp only [map_zero, sub_zero] at hq hqX
  refine ⟨Polynomial.rootMultiplicity 0 p, fun W hW htW => ?_⟩
  set a := Polynomial.rootMultiplicity 0 p
  have hk := hW.2
  have ht : t ∈ W := (W.mem_or_inv_mem t).resolve_right htW
  have hc0 : q.coeff 0 ≠ 0 := fun h => hqX (Polynomial.X_dvd_iff.mpr h)
  obtain ⟨r, hr⟩ : Polynomial.X ∣ q - Polynomial.C (q.coeff 0) := by
    rw [Polynomial.X_dvd_iff]; simp
  have he : Polynomial.aeval t q = algebraMap k F (q.coeff 0) + t * Polynomial.aeval t r := by
    have := congrArg (Polynomial.aeval t) (show q = Polynomial.C (q.coeff 0) + Polynomial.X * r by
      rw [← hr]; ring)
    simpa using this
  have hpe : Polynomial.aeval t p = t ^ a * Polynomial.aeval t q := by
    rw [hq]; simp
  have he0 : Polynomial.aeval t q ≠ 0 := fun h => hp0 (by rw [hpe, h, mul_zero])
  have hinv : (Polynomial.aeval t q)⁻¹ ∈ W := by
    by_contra hnot
    have heW : Polynomial.aeval t q ∈ W := aeval_mem_valuationSubring W hk ht q
    have hrW : Polynomial.aeval t r ∈ W := aeval_mem_valuationSubring W hk ht r
    have hnu : ¬ IsUnit (⟨Polynomial.aeval t q, heW⟩ : W) := by
      rintro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      apply hnot
      have : (Polynomial.aeval t q)⁻¹ = (b : F) := by
        apply inv_eq_of_mul_eq_one_right
        simpa using congrArg Subtype.val hb
      rw [this]; exact b.2
    have htnu : ¬ IsUnit (⟨t, ht⟩ : W) := by
      rintro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
      apply htW
      have : t⁻¹ = (b : F) := by
        apply inv_eq_of_mul_eq_one_right
        simpa using congrArg Subtype.val hb
      rw [this]; exact b.2
    have h1 : (⟨Polynomial.aeval t q, heW⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h2 : (⟨t, ht⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
      (IsLocalRing.mem_maximalIdeal _).mpr htnu
    have h3 : (⟨algebraMap k F (q.coeff 0), hk _⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
      have : (⟨algebraMap k F (q.coeff 0), hk _⟩ : W) =
          ⟨Polynomial.aeval t q, heW⟩ - ⟨t, ht⟩ * ⟨Polynomial.aeval t r, hrW⟩ := by
        apply Subtype.ext; simp [he]
      rw [this]
      exact Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ h2)
    have h4 := (IsLocalRing.mem_maximalIdeal _).mp h3
    apply h4
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap k F (q.coeff 0)⁻¹, hk _⟩, ?_⟩
    apply Subtype.ext
    simp [hc0]
  have := W.mul_mem _ _ hinv (hpV W hk ht)
  have h5 : t ^ a * w = (Polynomial.aeval t q)⁻¹ * (Polynomial.aeval t p * w) := by
    rw [hpe]; field_simp
  rw [h5]; exact this

theorem exists_lattice {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] :
    ∃ δ : ℕ, ∀ N : ℕ, ∃ A : Submodule k F,
      Module.finrank k A = Module.finrank (IntermediateField.adjoin k {t}) F * (N + 1) ∧
      (∀ f ∈ A, ∀ V' : ValuationSubring F, IsPl k V' → t⁻¹ ∈ V' → f ∈ V') ∧
      (∀ f ∈ A, ∀ W : ValuationSubring F, IsPl k W → t⁻¹ ∉ W → t ^ (N + δ) * f ∈ W) := by
  classical
  set L := IntermediateField.adjoin k {t} with hLdef
  have ht0 : t ≠ 0 := fun h => ht (by rw [h]; exact isAlgebraic_zero)
  have hutr : Transcendental k t⁻¹ := fun hal => ht (by simpa using hal.inv)
  have huL : t⁻¹ ∈ L := inv_mem (IntermediateField.mem_adjoin_simple_self k t)
  have hL : IntermediateField.adjoin k {t⁻¹} = L := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]; exact huL
    · rw [hLdef, IntermediateField.adjoin_simple_le_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
      simpa using this
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  have alg : ∀ w : F, IsAlgebraic L w := fun w => Algebra.IsAlgebraic.isAlgebraic w
  set n := Module.finrank L F with hn
  let b : Module.Basis (Fin n) L F := Module.finBasis L F
  have hex : ∀ i, ∃ p : Polynomial k, Polynomial.aeval t⁻¹ p ≠ 0 ∧ ∀ V : ValuationSubring F,
      (∀ a : k, algebraMap k F a ∈ V) → t⁻¹ ∈ V → Polynomial.aeval t⁻¹ p * b i ∈ V := fun i =>
    exists_mul_mem t⁻¹ (b i) (by rw [hL]; exact alg _)
  choose p hp0 hpV using hex
  let cL : Fin n → L := fun i => Polynomial.aeval (⟨t⁻¹, huL⟩ : L) (p i)
  have hcL : ∀ i, ((cL i : L) : F) = Polynomial.aeval t⁻¹ (p i) := fun i => by
    have := Polynomial.aeval_algHom_apply L.val (⟨t⁻¹, huL⟩ : L) (p i)
    simpa using this.symm
  have hcL0 : ∀ i, cL i ≠ 0 := fun i h => hp0 i (by rw [← hcL, h]; rfl)
  let w : Fin n → F := fun i => cL i • b i
  have hwdef : ∀ i, w i = Polynomial.aeval t⁻¹ (p i) * b i := fun i => by
    show cL i • b i = _
    rw [IntermediateField.smul_def, Algebra.smul_def]; simp [hcL]
  have hw_mem : ∀ i (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → t⁻¹ ∈ V →
      w i ∈ V := fun i V hk hs => by rw [hwdef]; exact hpV i V hk hs
  have hwL : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have : ∑ i, (g i * cL i) • b i = 0 := by
      rw [← hg]; exact Finset.sum_congr rfl fun i _ => by simp [w, smul_smul]
    have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent _ this i
    exact (mul_eq_zero.mp h2).resolve_right (hcL0 i)
  choose a ha using fun i => exists_pow_mul_mem (t := t) (w i) (alg _)
  refine ⟨Finset.univ.sup a, fun N => ?_⟩
  let v : Fin (N + 1) × Fin n → F := fun x => t⁻¹ ^ (x.1 : ℕ) * w x.2
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    let P : Fin n → Polynomial k := fun i =>
      ∑ j : Fin (N + 1), Polynomial.C (g (j, i)) * Polynomial.X ^ (j : ℕ)
    let aL : Fin n → L := fun i => Polynomial.aeval (⟨t⁻¹, huL⟩ : L) (P i)
    have haL : ∀ i, ((aL i : L) : F) = Polynomial.aeval t⁻¹ (P i) := fun i => by
      have := Polynomial.aeval_algHom_apply L.val (⟨t⁻¹, huL⟩ : L) (P i)
      simpa using this.symm
    have hsum : ∑ i, aL i • w i = 0 := by
      rw [← hg, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IntermediateField.smul_def, haL, smul_eq_mul]
      simp only [P, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, Algebra.smul_def]
      ring
    have h1 := Fintype.linearIndependent_iff.mp hwL _ hsum x.2
    have h2 : Polynomial.aeval t⁻¹ (P x.2) = 0 := by rw [← haL, h1]; rfl
    have h3 : P x.2 = 0 := by
      have := (transcendental_iff_injective.mp hutr)
      exact this (by simpa using h2)
    have h4 := congrArg (fun q => Polynomial.coeff q (x.1 : ℕ)) h3
    simpa [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj] using h4
  refine ⟨Submodule.span k (Set.range v), ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card hli]
    simp [mul_comm]
  · intro f hf V' hV' hu
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact V'.mul_mem _ _ (V'.pow_mem hu _) (hw_mem _ V' hV'.2 hu)
    | zero => exact V'.zero_mem
    | add x y _ _ hx hy => exact V'.add_mem _ _ hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def]; exact V'.mul_mem _ _ (hV'.2 c) hx
  · intro f hf W hW hu
    have htW : t ∈ W := (W.mem_or_inv_mem t).resolve_right hu
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨j, i⟩, rfl⟩ := hx
      have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
      have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.2
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hjN
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hai
      have key : t ^ (N + Finset.univ.sup a) * v (j, i) =
          t ^ m * t ^ d * (t ^ (a i) * w i) := by
        simp only [v]
        have e : N + Finset.univ.sup a = m + (j : ℕ) + d + a i := by omega
        rw [e]
        have hj : t ^ (j : ℕ) * t⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow]; simp [ht0]
        simp only [pow_add]
        linear_combination (t ^ m * t ^ d * t ^ (a i) * w i) * hj
      rw [key]
      exact W.mul_mem _ _ (W.mul_mem _ _ (W.pow_mem htW _) (W.pow_mem htW _)) (ha i W hW hu)
    | zero => simpa using W.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem _ _ hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_left_comm]; exact W.mul_mem _ _ (hW.2 c) hx

end KLOS.Rat.RR
end
