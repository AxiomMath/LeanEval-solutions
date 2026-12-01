module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Tactic
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistLevelMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalTranslation
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexDomainIntegral

set_option maxSynthPendingDepth 3

/-!
# Translation-normalised congruence subgroup (twist adjointness, group part)

`Lset q = {γ ∈ SL₂(ℤ) : q³ ∣ c, q² ∣ a - 1, q² ∣ d - 1}`.  It is contained in `Γ₀(q²)`, has finite index, and is
normalised by every translation `z ↦ z + m/q`:  `γ (z + m/q) + ...` — precisely
`(m/q) +ᵥ (γ • z) = γ' • ((m/q) +ᵥ z)` with `γ' ∈ Lset q` (`exists_conj`).
-/

@[expose] public section
noncomputable section
namespace DirichletWeylBound.POS.Two.TwistShift
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

/-- The subgroup `{c ≡ 0 (q³), a ≡ d ≡ 1 (q²)}` of `SL₂(ℤ)`. -/
def Lset (q : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {g | (q : ℤ) ^ 3 ∣ g 1 0 ∧ (q : ℤ) ^ 2 ∣ g 0 0 - 1 ∧ (q : ℤ) ^ 2 ∣ g 1 1 - 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨⟨c1, hc1⟩, ⟨a1, ha1⟩, ⟨d1, hd1⟩⟩ ⟨⟨c2, hc2⟩, ⟨a2, ha2⟩, ⟨d2, hd2⟩⟩
    have ha1' : a 0 0 = 1 + (q : ℤ) ^ 2 * a1 := by linarith
    have hd1' : a 1 1 = 1 + (q : ℤ) ^ 2 * d1 := by linarith
    have ha2' : b 0 0 = 1 + (q : ℤ) ^ 2 * a2 := by linarith
    have hd2' : b 1 1 = 1 + (q : ℤ) ^ 2 * d2 := by linarith
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨c1 * (1 + (q : ℤ) ^ 2 * a2) + (1 + (q : ℤ) ^ 2 * d1) * c2, by
        rw [hc1, hc2, ha2', hd1']; ring⟩
    · exact ⟨a1 + a2 + (q : ℤ) ^ 2 * a1 * a2 + a 0 1 * q * c2, by
        rw [hc2, ha1', ha2']; ring⟩
    · exact ⟨d1 + d2 + (q : ℤ) ^ 2 * d1 * d2 + b 0 1 * q * c1, by
        rw [hc1, hd1', hd2']; ring⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using ha1
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using ha3
    · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using ha2

section Conj

variable (q : ℕ) (g : SL(2, ℤ)) (k e : ℤ) (hC : g 1 0 = (q : ℤ) ^ 2 * k) (he : g 1 1 - g 0 0 = q * e)

include hC he

/-- Integral conjugate of `g` by the translation `z ↦ z + m/q`. -/
def conjMat (m : ℤ) : SL(2, ℤ) :=
  ⟨!![g 0 0 + m * q * k, g 0 1 + m * e - m ^ 2 * k; (q : ℤ) ^ 2 * k, g 1 1 - m * q * k], by
    rw [Matrix.det_fin_two_of]
    have hd : g 0 0 * g 1 1 - g 0 1 * ((q : ℤ) ^ 2 * k) = 1 := by
      simpa only [Matrix.det_fin_two, hC] using g.property
    have h1 : g 1 1 = g 0 0 + q * e := by linarith
    rw [h1] at hd ⊢
    linear_combination hd⟩

/-- Exact rational-translation geometry. -/
lemma conjMat_point [NeZero q] (m : ℤ) (z : ℍ) :
    conjMat q g k e hC he m • (((m : ℝ) / (q : ℝ)) +ᵥ z) = ((m : ℝ) / (q : ℝ)) +ᵥ (g • z) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_vadd, coe_vadd, coe_specialLinearGroup_apply]
  simp only [conjMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, algebraMap_int_eq, Int.coe_castRingHom, hC]
  push_cast
  have he' : (g 1 1 : ℂ) = g 0 0 + q * e := by exact_mod_cast (by linarith : g 1 1 = g 0 0 + q * e)
  have hz : (q : ℂ) ^ 2 * k * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (mapGL ℝ g) z
    change (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) ≠ 0 at h
    push_cast at h
    simpa only [hC, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
  have hden : (q : ℂ) ^ 2 * k * ((m : ℂ) / (q : ℂ) + (z : ℂ)) + ((g 1 1 : ℂ) - m * q * k)
      = (q : ℂ) ^ 2 * k * (z : ℂ) + (g 1 1 : ℂ) := by field_simp; ring
  rw [hden]
  field_simp
  rw [he']
  ring

omit hC he in
variable {q} in
lemma Lset_le_Gamma0_sq {g : SL(2, ℤ)} (hg : g ∈ Lset q) : g ∈ Gamma0 (q * q) := by
  obtain ⟨⟨c, hc⟩, -, -⟩ := hg
  rw [Gamma0_mem]
  have : (g 1 0 : ZMod (q * q)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨q * c, by rw [hc]; push_cast; ring⟩
  exact this

omit hC he in
variable {q} in
lemma Lset_le_Gamma0 {g : SL(2, ℤ)} (hg : g ∈ Lset q) : g ∈ Gamma0 q := by
  obtain ⟨⟨c, hc⟩, -, -⟩ := hg
  rw [Gamma0_mem]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨q ^ 2 * c, by rw [hc]; ring⟩

omit hC he in
variable {q} in
lemma Lset_d_one {g : SL(2, ℤ)} (hg : g ∈ Lset q) : (g 1 1 : ZMod q) = 1 := by
  obtain ⟨-, -, ⟨d, hd⟩⟩ := hg
  have : g 1 1 = 1 + (q : ℤ) ^ 2 * d := by linarith
  rw [this]; push_cast; simp

omit hC he in
instance instFiniteIndexLset [NeZero q] : (Lset q).FiniteIndex := by
  refine Subgroup.finiteIndex_of_le (H := Gamma (q ^ 3)) ?_
  intro g hg
  rw [Gamma_mem] at hg
  obtain ⟨h00, h01, h10, h11⟩ := hg
  have key : ∀ x : ℤ, (x : ZMod (q ^ 3)) = 1 → (q : ℤ) ^ 2 ∣ x - 1 := by
    intro x hx
    have : ((x - 1 : ℤ) : ZMod (q ^ 3)) = 0 := by push_cast; rw [hx]; simp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact (pow_dvd_pow (q : ℤ) (by norm_num : 2 ≤ 3)).trans (by simpa using this)
  refine ⟨?_, key _ h00, key _ h11⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h10
  simpa using h10

omit hC he in
variable {q} in
/-- `Lset q` is normalised by the translations `z ↦ z + m/q`. -/
lemma exists_conj [NeZero q] {g : SL(2, ℤ)} (hg : g ∈ Lset q) (m : ℤ) :
    ∃ g' ∈ Lset q, ∀ z : ℍ, g' • (((m : ℝ) / (q : ℝ)) +ᵥ z) = ((m : ℝ) / (q : ℝ)) +ᵥ (g • z) := by
  obtain ⟨⟨c, hc⟩, ⟨a, ha⟩, ⟨d, hd⟩⟩ := hg
  have hC : g 1 0 = (q : ℤ) ^ 2 * ((q : ℤ) * c) := by rw [hc]; ring
  have he : g 1 1 - g 0 0 = q * ((q : ℤ) * (d - a)) := by linear_combination hd - ha
  refine ⟨conjMat q g _ _ hC he m, ⟨⟨c, ?_⟩, ⟨a + m * c, ?_⟩, ⟨d - m * c, ?_⟩⟩, ?_⟩
  · simp [conjMat]; ring
  · simp [conjMat]; linear_combination ha
  · simp [conjMat]; linear_combination hd
  · exact conjMat_point q g _ _ hC he m

end Conj

section Domain
open MeasureTheory HyperbolicQuotient

/-- Translation by `r : ℚ`, as a permutation of `ℍ`. -/
def trans (r : ℚ) : Equiv.Perm ℍ := AddAction.toPerm ((r : ℝ))

@[simp] lemma trans_apply (r : ℚ) (z : ℍ) : trans r z = (r : ℝ) +ᵥ z := rfl

lemma measurableEmbedding_trans (r : ℚ) : MeasurableEmbedding (trans r) := by
  have := measurableEmbedding_const_smul (α := ℍ) (FrickeRationalAffine.real (RationalTranslation.matrix r))
  convert this using 1
  funext z
  exact (RationalTranslation.point r z).symm

lemma measurePreserving_trans (r : ℚ) : MeasurePreserving (trans r) volume volume :=
  RationalTranslation.measure_preserving r

lemma trans_symm (r : ℚ) : (trans r).symm = trans (-r) := by
  ext z
  simp [trans]

/-- The translate of a subgroup domain by a translation normalising the subgroup is again a fundamental
domain. -/
lemma isFundamentalDomain_trans (L : Subgroup EffectiveModular) (r : ℚ)
    (h1 : ∀ g ∈ L, ∃ g' ∈ L, ∀ z : ℍ, g' • ((r : ℝ) +ᵥ z) = (r : ℝ) +ᵥ (g • z))
    (h2 : ∀ g ∈ L, ∃ g' ∈ L, ∀ z : ℍ, g' • ((-(r : ℝ)) +ᵥ z) = (-(r : ℝ)) +ᵥ (g • z)) :
    IsFundamentalDomain L (trans r '' subgroupDomain L) volume := by
  have hτ : ∀ y : ℍ, trans r ((-(r : ℝ)) +ᵥ y) = y := fun y => by simp [trans]
  have hτ' : ∀ y : ℍ, (-(r : ℝ)) +ᵥ trans r y = y := fun y => by simp [trans]
  -- `g' = τ⁻¹ g τ`
  have h2' : ∀ g ∈ L, ∃ g' ∈ L, ∀ x : ℍ, trans r (g' • x) = g • trans r x := by
    intro g hg
    obtain ⟨g', hg', h⟩ := h2 g hg
    refine ⟨g', hg', fun x => ?_⟩
    have := h (trans r x)
    rw [hτ'] at this
    rw [this, hτ]
  -- `g' = τ g τ⁻¹`
  have h1' : ∀ g ∈ L, ∃ g' ∈ L, ∀ x : ℍ, g' • trans r x = trans r (g • x) := by
    intro g hg
    obtain ⟨g', hg', h⟩ := h1 g hg
    exact ⟨g', hg', fun x => h x⟩
  choose! e he1 he2 using h2'
  choose! e' he1' he2' using h1'
  have hsm : ∀ (a b : EffectiveModular), (∀ x : ℍ, a • x = b • x) → a = b := fun a b h =>
    Subtype.ext (Equiv.ext fun x => h x)
  have hinj : Function.Injective (trans r) := (trans r).injective
  have hleft : ∀ g : L, (⟨e' (e g), he1' _ (he1 g.1 g.2)⟩ : L) = g := by
    intro g
    apply Subtype.ext
    apply hsm
    intro x
    have a1 := he2 g.1 g.2
    have a2 := he2' (e g.1) (he1 g.1 g.2)
    -- e' (e g) • τ y = τ (e g • y) = g • τ y
    obtain ⟨y, rfl⟩ := (trans r).surjective x
    show e' (e g.1) • trans r y = g.1 • trans r y
    rw [a2, a1]
  have hright : ∀ g : L, (⟨e (e' g), he1 _ (he1' g.1 g.2)⟩ : L) = g := by
    intro g
    apply Subtype.ext
    apply hsm
    intro x
    have a1 := he2' g.1 g.2
    have a2 := he2 (e' g.1) (he1' g.1 g.2)
    apply hinj
    show trans r (e (e' g.1) • x) = trans r (g.1 • x)
    rw [a2, a1]
  refine (subgroupDomain_fundamental L).image_of_equiv (trans r) ?_
    ⟨fun g => ⟨e g.1, he1 g.1 g.2⟩, fun g => ⟨e' g.1, he1' g.1 g.2⟩, ?_, ?_⟩ ?_
  · rw [trans_symm]
    exact (measurePreserving_trans (-r)).quasiMeasurePreserving
  · intro g; exact hleft g
  · intro g; exact hright g
  · intro g x
    exact he2 g.1 g.2 x

/-- Translation invariance of the integral over a normalised subgroup domain. -/
theorem translate_setIntegral (L : Subgroup EffectiveModular) (r : ℚ)
    (h1 : ∀ g ∈ L, ∃ g' ∈ L, ∀ z : ℍ, g' • ((r : ℝ) +ᵥ z) = (r : ℝ) +ᵥ (g • z))
    (h2 : ∀ g ∈ L, ∃ g' ∈ L, ∀ z : ℍ, g' • ((-(r : ℝ)) +ᵥ z) = (-(r : ℝ)) +ᵥ (g • z))
    (k : ℍ → ℂ) (hk : ∀ g : L, ∀ z, k (g • z) = k z) :
    (IntegrableOn (fun z => k ((r : ℝ) +ᵥ z)) (subgroupDomain L) ↔ IntegrableOn k (subgroupDomain L)) ∧
      ∫ z in subgroupDomain L, k ((r : ℝ) +ᵥ z) = ∫ z in subgroupDomain L, k z := by
  have hfd := isFundamentalDomain_trans L r h1 h2
  have hD := subgroupDomain_fundamental L
  refine ⟨?_, ?_⟩
  · rw [hD.integrableOn_iff hfd hk]
    exact ((measurePreserving_trans r).integrableOn_image (measurableEmbedding_trans r)).symm
  · rw [hD.setIntegral_eq hfd hk]
    exact ((measurePreserving_trans r).setIntegral_image_emb (measurableEmbedding_trans r) k _).symm

/-- Integrability descends to a finite-index subgroup domain. -/
lemma integrableOn_subgroupDomain_of_le (H L : Subgroup EffectiveModular) (hLH : L ≤ H)
    [(L.subgroupOf H).FiniteIndex] (f : ℍ → ℂ)
    (hf : ∀ g : H, ∀ z : ℍ, f (g • z) = f z) (hi : IntegrableOn f (subgroupDomain H)) :
    IntegrableOn f (subgroupDomain L) := by
  let : Fintype (H ⧸ L.subgroupOf H) := Fintype.ofFinite _
  have h := RelativePrincipalDomain.unfold_integral H (L.subgroupOf H) f
    (by intro i; simpa only [hf] using hi)
    (by simp only [hf]; exact (hasSum_fintype _).summable)
  rw [(FiniteIndexDomainIntegral.fundamental_subgroupOf H L hLH).integrableOn_iff
    (RelativePrincipalDomain.fundamental H (L.subgroupOf H)) (fun g z => hf g.val z)]
  exact h.1

/-- The effective image of `Lset q`. -/
def Leff (q : ℕ) : Subgroup EffectiveModular := (Lset q).map effectiveProjection

variable {q : ℕ}

lemma mem_Leff {g : EffectiveModular} : g ∈ Leff q ↔ ∃ γ ∈ Lset q, effectiveProjection γ = g :=
  Subgroup.mem_map

lemma Leff_le_gamma0 (N : ℕ) (h : Lset q ≤ Gamma0 N) : Leff q ≤ effectiveGamma0 N :=
  Subgroup.map_mono h

instance Leff_finiteIndex [NeZero q] : (Leff q).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr fun h =>
    (Subgroup.FiniteIndex.index_ne_zero (H := Lset q)) <|
      Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd (Lset q) effectiveProjection_surjective)

lemma Leff_subgroupOf_finiteIndex [NeZero q] (H : Subgroup EffectiveModular) (h : Leff q ≤ H) :
    ((Leff q).subgroupOf H).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff]
  have := Subgroup.relIndex_dvd_index_of_le h
  intro h0
  have h1 : (Leff q).relIndex H = 0 := h0
  rw [h1] at this
  exact Subgroup.FiniteIndex.index_ne_zero (H := Leff q) (Nat.eq_zero_of_zero_dvd this)

lemma Leff_invariant {k : ℍ → ℂ} (hk : ∀ γ ∈ Lset q, ∀ z : ℍ, k (γ • z) = k z) :
    ∀ g : Leff q, ∀ z, k (g • z) = k z := by
  rintro ⟨g, hg⟩ z
  obtain ⟨γ, hγ, rfl⟩ := mem_Leff.mp hg
  exact hk γ hγ z

/-- `Leff q` is normalised by translation by `m/q`. -/
lemma Leff_conj [NeZero q] (m : ℤ) :
    (∀ g ∈ Leff q, ∃ g' ∈ Leff q, ∀ z : ℍ,
      g' • ((((m : ℚ) / (q : ℚ) : ℚ) : ℝ) +ᵥ z) = (((m : ℚ) / (q : ℚ) : ℚ) : ℝ) +ᵥ (g • z)) := by
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := mem_Leff.mp hg
  obtain ⟨γ', hγ', h⟩ := exists_conj hγ m
  refine ⟨effectiveProjection γ', Subgroup.mem_map_of_mem _ hγ', fun z => ?_⟩
  have := h z
  push_cast
  exact this

/-- Translation by `m/q` preserves integrability and the integral over the `Leff q`-domain of any
`Lset q`-invariant function. -/
theorem Leff_translate [NeZero q] (m : ℤ) (k : ℍ → ℂ) (hk : ∀ γ ∈ Lset q, ∀ z : ℍ, k (γ • z) = k z) :
    (IntegrableOn (fun z => k (((m : ℝ) / (q : ℝ)) +ᵥ z)) (subgroupDomain (Leff q)) ↔
      IntegrableOn k (subgroupDomain (Leff q))) ∧
    ∫ z in subgroupDomain (Leff q), k (((m : ℝ) / (q : ℝ)) +ᵥ z) =
      ∫ z in subgroupDomain (Leff q), k z := by
  have e1 : ((((m : ℚ) / (q : ℚ) : ℚ)) : ℝ) = (m : ℝ) / (q : ℝ) := by push_cast; ring
  have e2 : -((((m : ℚ) / (q : ℚ) : ℚ)) : ℝ) = (((((-m : ℤ) : ℚ) / (q : ℚ) : ℚ)) : ℝ) := by
    push_cast; ring
  have := translate_setIntegral (Leff q) ((m : ℚ) / (q : ℚ)) (Leff_conj m)
    (by rw [e2]; exact Leff_conj (-m)) k (Leff_invariant hk)
  rwa [e1] at this

end Domain

end DirichletWeylBound.POS.Two.TwistShift
