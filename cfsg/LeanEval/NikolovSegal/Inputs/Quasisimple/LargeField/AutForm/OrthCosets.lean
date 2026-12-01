module

public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
import TauCeti.Algebra.Group.Units.Basic
public import CFSG.ClassicalGroups.Orthogonal.CharTwoReflectGen
public import CFSG.LieType.Universal.SpinOmega.Reflections

/-!
# `O/Ω` coset representatives for `q` odd (node `lf-autform`)

From `orthogonalGroup_index_four`: `Ω = ker (det, spinor norm)` has index `4` in `O(Q)`, so any four
isometries with pairwise distinct `(det, spinor norm)` are coset representatives
(`af_orth_cosets_of_injective`).  Instances: `1, s₁, s_ν, s₁ s_ν` (reflections in `e + f`,
`e + ν f`; `af_orth_cosets`), and, in odd dimension, `1, -1, h, -h` with `h = s₁ s_ν`
(`af_orth_cosets_odd`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
  CFSG.ClassicalInvolution
open scoped commutatorElement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Finite K] {Q : QuadraticForm K V}

theorem af_orth_cosets_of_injective [Invertible (2 : K)] (hQ : (polarBilin Q).Nondegenerate)
    {P₁ P₂ P₃ : HypPair Q} (h₁₂ : P₁.Orth P₂) (h₁₃ : P₁.Orth P₃) (h₂₃ : P₂.Orth P₃)
    (u : Fin 4 → TauCeti.QuadraticMap.orthogonalGroup Q)
    (hu : Function.Injective fun i => detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp hQ)
      (u i))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ i, (g : V ≃ₗ[K] V) * ((u i : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V)⁻¹ ∈
      elementaryGroup Q := by
  classical
  revert g hu u
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  obtain ⟨hcard, hmem⟩ := orthogonalGroup_index_four hQ h₁₂ h₁₃ h₂₃
  set O := TauCeti.QuadraticMap.orthogonalGroup Q with hO
  set E := elementaryGroup Q with hE
  have hEO : E ≤ O := elementaryGroup_le_orthogonalGroup Q
  set Φ := detSpinorNorm hQ' with hΦ
  have hker : Φ.ker = E.subgroupOf O := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact (hmem x).symm
  have hindex : Φ.ker.index = 4 := by
    have h1 := Subgroup.card_mul_index Φ.ker
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEO).toEquiv, hcard] at h1
    have hEfin : Finite E := Finite.of_injective (Subgroup.inclusion hEO)
      (Subgroup.inclusion_injective hEO)
    have hE0 : 0 < Nat.card E := Nat.card_pos
    rw [hker]
    refine Nat.eq_of_mul_eq_mul_left hE0 ?_
    rw [h1]
    ring
  have hrange : Nat.card Φ.range = 4 := by rw [← Subgroup.index_ker, hindex]
  intro u hu g
  let T : Finset (Kˣ × Multiplicative (SquareClassGroup K)) := Finset.univ.image fun i => Φ (u i)
  have hTcard : T.card = 4 := by
    rw [Finset.card_image_of_injective _ hu]
    simp
  have hTsub : (T : Set (Kˣ × Multiplicative (SquareClassGroup K))) ⊆
      ((Φ.range : Subgroup _) : Set (Kˣ × Multiplicative (SquareClassGroup K))) := by
    intro x hx
    simp only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, rfl⟩
  have hfin : ((Φ.range : Subgroup _) :
      Set (Kˣ × Multiplicative (SquareClassGroup K))).Finite := Set.toFinite _
  have hrangeEq : (T : Set (Kˣ × Multiplicative (SquareClassGroup K))) =
      ((Φ.range : Subgroup _) : Set (Kˣ × Multiplicative (SquareClassGroup K))) := by
    refine Set.eq_of_subset_of_ncard_le hTsub ?_ hfin
    rw [Set.ncard_coe_finset, hTcard]
    have : (((Φ.range : Subgroup _) :
        Set (Kˣ × Multiplicative (SquareClassGroup K)))).ncard = Nat.card Φ.range :=
      (Nat.card_coe_set_eq _).symm
    omega
  have hgT : Φ g ∈ (T : Set (Kˣ × Multiplicative (SquareClassGroup K))) := by
    rw [hrangeEq]; exact ⟨g, rfl⟩
  simp only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hgT
  obtain ⟨i, hi⟩ := hgT
  refine ⟨i, ?_⟩
  have : Φ (g * (u i)⁻¹) = 1 := by rw [map_mul, map_inv, ← hi, mul_inv_cancel]
  exact (hmem (g * (u i)⁻¹)).2 this

theorem af_orth_cosets [Invertible (2 : K)] (hQ : (polarBilin Q).Nondegenerate)
    {P₁ P₂ P₃ : HypPair Q} (h₁₂ : P₁.Orth P₂) (h₁₃ : P₁.Orth P₃) (h₂₃ : P₂.Orth P₃)
    {ν : K} (hν : ¬ IsSquare ν) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ r : V ≃ₗ[K] V, (r = 1 ∨ r = reflect Q (P₁.e + (1 : K) • P₁.f) ∨
      r = reflect Q (P₁.e + ν • P₁.f) ∨
      r = reflect Q (P₁.e + (1 : K) • P₁.f) * reflect Q (P₁.e + ν • P₁.f)) ∧
      (g : V ≃ₗ[K] V) * r⁻¹ ∈ elementaryGroup Q := by
  classical
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  set Φ := detSpinorNorm hQ' with hΦ
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
  set v₁ : V := P₁.e + (1 : K) • P₁.f with hv₁def
  set vν : V := P₁.e + ν • P₁.f with hvνdef
  have hv₁ : Q v₁ = 1 := map_hypPair_add_smul P₁ 1
  have hvν : Q vν = ν := map_hypPair_add_smul P₁ ν
  have inv1 : Invertible (Q v₁) := invertibleOfNonzero (by rw [hv₁]; exact one_ne_zero)
  have invν : Invertible (Q vν) := invertibleOfNonzero (by rw [hvν]; exact hν0)
  set s₁ : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q v₁ with hs₁def
  set sν : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q vν with hsνdef
  have hu₁ : unitOfInvertible (Q v₁) = 1 := Units.ext (by simp [hv₁])
  have hΦs₁ : Φ s₁ = (-1, 1) := by
    rw [hs₁def, hΦ, detSpinorNorm_reflectionOrthogonal, hu₁, map_one]
  have hσν : squareClassHom (unitOfInvertible (Q vν)) ≠ 1 := by
    intro h
    have h1 : unitOfInvertible (Q vν) ∈ (squareClassHom (K := K)).ker := h
    rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h1
    exact hν (by simpa [hvν] using h1)
  have hΦsν : Φ sν = (-1, squareClassHom (unitOfInvertible (Q vν))) := by
    rw [hsνdef, hΦ, detSpinorNorm_reflectionOrthogonal]
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    apply h2
    have := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this
  set c := squareClassHom (unitOfInvertible (Q vν)) with hc
  have hΦ1 : Φ 1 = (1, 1) := by rw [map_one]; rfl
  have hΦab : Φ (s₁ * sν) = (1, c) := by
    rw [map_mul, hΦs₁, hΦsν]
    ext
    · simp
    · simp
  have d01 : ((1 : Kˣ), (1 : Multiplicative (SquareClassGroup K))) ≠ (-1, 1) :=
    fun h => hneg (congrArg Prod.fst h).symm
  have d02 : ((1 : Kˣ), (1 : Multiplicative (SquareClassGroup K))) ≠ (-1, c) :=
    fun h => hneg (congrArg Prod.fst h).symm
  have d03 : ((1 : Kˣ), (1 : Multiplicative (SquareClassGroup K))) ≠ (1, c) :=
    fun h => hσν (congrArg Prod.snd h).symm
  have d12 : ((-1 : Kˣ), (1 : Multiplicative (SquareClassGroup K))) ≠ (-1, c) :=
    fun h => hσν (congrArg Prod.snd h).symm
  have d13 : ((-1 : Kˣ), (1 : Multiplicative (SquareClassGroup K))) ≠ (1, c) :=
    fun h => hneg (congrArg Prod.fst h)
  have d23 : ((-1 : Kˣ), c) ≠ (1, c) := fun h => hneg (congrArg Prod.fst h)
  have hinj : Function.Injective fun i : Fin 4 =>
      Φ (![1, s₁, sν, s₁ * sν] i) := by
    intro i j hij
    simp only at hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first
      | exact absurd hij.symm ‹_› | exact absurd hij ‹_› | rfl
  obtain ⟨i, hi⟩ := af_orth_cosets_of_injective hQ h₁₂ h₁₃ h₂₃ _ hinj g
  have hcoe1 : ((s₁ : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q v₁ :=
    coe_reflectionOrthogonal_eq_reflect v₁
  have hcoeν : ((sν : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q vν :=
    coe_reflectionOrthogonal_eq_reflect vν
  fin_cases i
  · exact ⟨1, Or.inl rfl, by simpa using hi⟩
  · exact ⟨reflect Q v₁, Or.inr (Or.inl rfl), by simpa [hcoe1] using hi⟩
  · exact ⟨reflect Q vν, Or.inr (Or.inr (Or.inl rfl)), by simpa [hcoeν] using hi⟩
  · exact ⟨reflect Q v₁ * reflect Q vν, Or.inr (Or.inr (Or.inr rfl)), by
      simpa [hcoe1, hcoeν] using hi⟩

/-- Odd dimension: `1, -1, h, -h` with `h = s₁ s_ν` are coset representatives of `Ω` in `O`. -/
theorem af_orth_cosets_odd [Invertible (2 : K)] (hQ : (polarBilin Q).Nondegenerate)
    {P₁ P₂ P₃ : HypPair Q} (h₁₂ : P₁.Orth P₂) (h₁₃ : P₁.Orth P₃) (h₂₃ : P₂.Orth P₃)
    {ν : K} (hν : ¬ IsSquare ν) (hodd : Odd (Module.finrank K V))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ r : V ≃ₗ[K] V, (r = 1 ∨ r = LinearEquiv.neg K ∨
      r = reflect Q (P₁.e + (1 : K) • P₁.f) * reflect Q (P₁.e + ν • P₁.f) ∨
      r = LinearEquiv.neg K *
        (reflect Q (P₁.e + (1 : K) • P₁.f) * reflect Q (P₁.e + ν • P₁.f))) ∧
      (g : V ≃ₗ[K] V) * r⁻¹ ∈ elementaryGroup Q := by
  classical
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  set Φ := detSpinorNorm hQ' with hΦ
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
  set v₁ : V := P₁.e + (1 : K) • P₁.f with hv₁def
  set vν : V := P₁.e + ν • P₁.f with hvνdef
  have hv₁ : Q v₁ = 1 := map_hypPair_add_smul P₁ 1
  have hvν : Q vν = ν := map_hypPair_add_smul P₁ ν
  have inv1 : Invertible (Q v₁) := invertibleOfNonzero (by rw [hv₁]; exact one_ne_zero)
  have invν : Invertible (Q vν) := invertibleOfNonzero (by rw [hvν]; exact hν0)
  set s₁ : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q v₁ with hs₁def
  set sν : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q vν with hsνdef
  have hu₁ : unitOfInvertible (Q v₁) = 1 := Units.ext (by simp [hv₁])
  have hΦs₁ : Φ s₁ = (-1, 1) := by
    rw [hs₁def, hΦ, detSpinorNorm_reflectionOrthogonal, hu₁, map_one]
  have hσν : squareClassHom (unitOfInvertible (Q vν)) ≠ 1 := by
    intro h
    have h1 : unitOfInvertible (Q vν) ∈ (squareClassHom (K := K)).ker := h
    rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h1
    exact hν (by simpa [hvν] using h1)
  have hΦsν : Φ sν = (-1, squareClassHom (unitOfInvertible (Q vν))) := by
    rw [hsνdef, hΦ, detSpinorNorm_reflectionOrthogonal]
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    apply h2
    have := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this
  set c := squareClassHom (unitOfInvertible (Q vν)) with hc
  have hΦab : Φ (s₁ * sν) = (1, c) := by
    rw [map_mul, hΦs₁, hΦsν]
    ext
    · simp
    · simp
  set ng : TauCeti.QuadraticMap.orthogonalGroup Q := QuadraticMap.negOrthogonal Q with hng
  have hΦng : (Φ ng).1 = -1 := by
    rw [hΦ, detSpinorNorm_apply, QuadraticMap.orthogonalDet_apply, QuadraticMap.coe_negOrthogonal]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change LinearMap.det (-(LinearMap.id : V →ₗ[K] V)) = _
    rw [show (-(LinearMap.id : V →ₗ[K] V)) = (-1 : K) • LinearMap.id by ext x; simp,
      LinearMap.det_smul, LinearMap.det_id, mul_one, hodd.neg_one_pow]
    simp
  set c0 := (Φ ng).2 with hc0
  have hΦng' : Φ ng = (-1, c0) := Prod.ext hΦng rfl
  have hΦ1 : Φ 1 = (1, 1) := by rw [map_one]; rfl
  have hΦngab : Φ (ng * (s₁ * sν)) = (-1, c0 * c) := by
    rw [map_mul, hΦng', hΦab]
    ext
    · simp
    · simp
  have e01 : Φ 1 ≠ Φ ng := by
    rw [hΦ1, hΦng']; exact fun h => hneg (congrArg Prod.fst h).symm
  have e02 : Φ 1 ≠ Φ (s₁ * sν) := by
    rw [hΦ1, hΦab]; exact fun h => hσν (congrArg Prod.snd h).symm
  have e03 : Φ 1 ≠ Φ (ng * (s₁ * sν)) := by
    rw [hΦ1, hΦngab]; exact fun h => hneg (congrArg Prod.fst h).symm
  have e12 : Φ ng ≠ Φ (s₁ * sν) := by
    rw [hΦng', hΦab]; exact fun h => hneg (congrArg Prod.fst h)
  have e13 : Φ ng ≠ Φ (ng * (s₁ * sν)) := by
    rw [hΦng', hΦngab]
    intro h
    have h2 : c0 = c0 * c := congrArg Prod.snd h
    exact hσν (mul_eq_left.mp h2.symm)
  have e23 : Φ (s₁ * sν) ≠ Φ (ng * (s₁ * sν)) := by
    rw [hΦab, hΦngab]; exact fun h => hneg (congrArg Prod.fst h).symm
  have hinj : Function.Injective fun i : Fin 4 =>
      Φ (![1, ng, s₁ * sν, ng * (s₁ * sν)] i) := by
    intro i j hij
    simp only at hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij e01 | exact absurd hij.symm e01
      | exact absurd hij e02 | exact absurd hij.symm e02
      | exact absurd hij e03 | exact absurd hij.symm e03
      | exact absurd hij e12 | exact absurd hij.symm e12
      | exact absurd hij e13 | exact absurd hij.symm e13
      | exact absurd hij e23 | exact absurd hij.symm e23
  obtain ⟨i, hi⟩ := af_orth_cosets_of_injective hQ h₁₂ h₁₃ h₂₃ _ hinj g
  have hcoe1 : ((s₁ : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q v₁ :=
    coe_reflectionOrthogonal_eq_reflect v₁
  have hcoeν : ((sν : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q vν :=
    coe_reflectionOrthogonal_eq_reflect vν
  have hcoeng : ((ng : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = LinearEquiv.neg K :=
    QuadraticMap.coe_negOrthogonal Q
  fin_cases i
  · exact ⟨1, Or.inl rfl, by simpa using hi⟩
  · exact ⟨LinearEquiv.neg K, Or.inr (Or.inl rfl), by simpa [hcoeng] using hi⟩
  · exact ⟨reflect Q v₁ * reflect Q vν, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [hcoe1, hcoeν] using hi⟩
  · exact ⟨LinearEquiv.neg K * (reflect Q v₁ * reflect Q vν), Or.inr (Or.inr (Or.inr rfl)), by
      simpa [hcoe1, hcoeν, hcoeng] using hi⟩

/-- Odd `q`: `1, s_t, h, s_t h` with `Q t = 1`, `h = s₁ s_ν` are coset representatives. -/
theorem af_orth_cosets_refl [Invertible (2 : K)] (hQ : (polarBilin Q).Nondegenerate)
    {P₁ P₂ P₃ : HypPair Q} (h₁₂ : P₁.Orth P₂) (h₁₃ : P₁.Orth P₃) (h₂₃ : P₂.Orth P₃)
    {ν : K} (hν : ¬ IsSquare ν) {t : V} (ht : Q t = 1)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ r : V ≃ₗ[K] V, (r = 1 ∨ r = reflect Q t ∨
      r = reflect Q (P₁.e + (1 : K) • P₁.f) * reflect Q (P₁.e + ν • P₁.f) ∨
      r = reflect Q t *
        (reflect Q (P₁.e + (1 : K) • P₁.f) * reflect Q (P₁.e + ν • P₁.f))) ∧
      (g : V ≃ₗ[K] V) * r⁻¹ ∈ elementaryGroup Q := by
  classical
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  set Φ := detSpinorNorm hQ' with hΦ
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
  set v₁ : V := P₁.e + (1 : K) • P₁.f with hv₁def
  set vν : V := P₁.e + ν • P₁.f with hvνdef
  have hv₁ : Q v₁ = 1 := map_hypPair_add_smul P₁ 1
  have hvν : Q vν = ν := map_hypPair_add_smul P₁ ν
  have inv1 : Invertible (Q v₁) := invertibleOfNonzero (by rw [hv₁]; exact one_ne_zero)
  have invν : Invertible (Q vν) := invertibleOfNonzero (by rw [hvν]; exact hν0)
  have invt : Invertible (Q t) := invertibleOfNonzero (by rw [ht]; exact one_ne_zero)
  set s₁ : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q v₁ with hs₁def
  set sν : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q vν with hsνdef
  set st : TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.reflectionOrthogonal Q t with hstdef
  have hu₁ : unitOfInvertible (Q v₁) = 1 := Units.ext (by simp [hv₁])
  have hut : unitOfInvertible (Q t) = 1 := Units.ext (by simp [ht])
  have hΦs₁ : Φ s₁ = (-1, 1) := by
    rw [hs₁def, hΦ, detSpinorNorm_reflectionOrthogonal, hu₁, map_one]
  have hΦst : Φ st = (-1, 1) := by
    rw [hstdef, hΦ, detSpinorNorm_reflectionOrthogonal, hut, map_one]
  have hσν : squareClassHom (unitOfInvertible (Q vν)) ≠ 1 := by
    intro h
    have h1 : unitOfInvertible (Q vν) ∈ (squareClassHom (K := K)).ker := h
    rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h1
    exact hν (by simpa [hvν] using h1)
  have hΦsν : Φ sν = (-1, squareClassHom (unitOfInvertible (Q vν))) := by
    rw [hsνdef, hΦ, detSpinorNorm_reflectionOrthogonal]
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    apply h2
    have := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this
  set c := squareClassHom (unitOfInvertible (Q vν)) with hc
  have hΦ1 : Φ 1 = (1, 1) := by rw [map_one]; rfl
  have hΦh : Φ (s₁ * sν) = (1, c) := by
    rw [map_mul, hΦs₁, hΦsν]
    ext
    · simp
    · simp
  have hΦsth : Φ (st * (s₁ * sν)) = (-1, c) := by
    rw [map_mul, hΦst, hΦh]
    ext
    · simp
    · simp
  have e01 : Φ 1 ≠ Φ st := by rw [hΦ1, hΦst]; exact fun h => hneg (congrArg Prod.fst h).symm
  have e02 : Φ 1 ≠ Φ (s₁ * sν) := by rw [hΦ1, hΦh]; exact fun h => hσν (congrArg Prod.snd h).symm
  have e03 : Φ 1 ≠ Φ (st * (s₁ * sν)) := by
    rw [hΦ1, hΦsth]; exact fun h => hneg (congrArg Prod.fst h).symm
  have e12 : Φ st ≠ Φ (s₁ * sν) := by rw [hΦst, hΦh]; exact fun h => hneg (congrArg Prod.fst h)
  have e13 : Φ st ≠ Φ (st * (s₁ * sν)) := by
    rw [hΦst, hΦsth]; exact fun h => hσν (congrArg Prod.snd h).symm
  have e23 : Φ (s₁ * sν) ≠ Φ (st * (s₁ * sν)) := by
    rw [hΦh, hΦsth]; exact fun h => hneg (congrArg Prod.fst h).symm
  have hinj : Function.Injective fun i : Fin 4 =>
      Φ (![1, st, s₁ * sν, st * (s₁ * sν)] i) := by
    intro i j hij
    simp only at hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij e01 | exact absurd hij.symm e01
      | exact absurd hij e02 | exact absurd hij.symm e02
      | exact absurd hij e03 | exact absurd hij.symm e03
      | exact absurd hij e12 | exact absurd hij.symm e12
      | exact absurd hij e13 | exact absurd hij.symm e13
      | exact absurd hij e23 | exact absurd hij.symm e23
  obtain ⟨i, hi⟩ := af_orth_cosets_of_injective hQ h₁₂ h₁₃ h₂₃ _ hinj g
  have hcoe1 : ((s₁ : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q v₁ :=
    coe_reflectionOrthogonal_eq_reflect v₁
  have hcoeν : ((sν : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q vν :=
    coe_reflectionOrthogonal_eq_reflect vν
  have hcoet : ((st : TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V) = reflect Q t :=
    coe_reflectionOrthogonal_eq_reflect t
  fin_cases i
  · exact ⟨1, Or.inl rfl, by simpa using hi⟩
  · exact ⟨reflect Q t, Or.inr (Or.inl rfl), by simpa [hcoet] using hi⟩
  · exact ⟨reflect Q v₁ * reflect Q vν, Or.inr (Or.inr (Or.inl rfl)), by
      simpa [hcoe1, hcoeν] using hi⟩
  · exact ⟨reflect Q t * (reflect Q v₁ * reflect Q vν), Or.inr (Or.inr (Or.inr rfl)), by
      simpa [hcoe1, hcoeν, hcoet] using hi⟩

/-- Cosets of a normal-in-`O` subgroup `E` when `O` is generated by elements lying in `E ∪ E s₀`. -/
theorem af_closure_cosets_two {G : Type*} [Group G] (E O : Subgroup G)
    (hnorm : ∀ g ∈ O, ∀ x ∈ E, g * x * g⁻¹ ∈ E) (S : Set G) (hS : O = Subgroup.closure S)
    (s₀ : G) (hs₀ : s₀ ∈ O) (hsq : s₀ * s₀ = 1) (hgen : ∀ s ∈ S, s ∈ E ∨ s * s₀⁻¹ ∈ E) :
    ∀ g ∈ O, g ∈ E ∨ g * s₀⁻¹ ∈ E := by
  intro g hg
  rw [hS] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hgen x hx
  | one => exact Or.inl E.one_mem
  | mul x y _ _ hx hy =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (E.mul_mem hx hy)
    · refine Or.inr ?_
      rw [mul_assoc]; exact E.mul_mem hx hy
    · refine Or.inr ?_
      have : x * y * s₀⁻¹ = (x * s₀⁻¹) * (s₀ * y * s₀⁻¹) := by group
      rw [this]; exact E.mul_mem hx (hnorm s₀ hs₀ y hy)
    · refine Or.inl ?_
      have e : x * y = (x * s₀⁻¹) * (s₀ * (y * s₀⁻¹) * s₀⁻¹) * (s₀ * s₀) := by group
      rw [e, hsq, mul_one]
      exact E.mul_mem hx (hnorm s₀ hs₀ _ hy)
  | inv x _ hx =>
    rcases hx with hx | hx
    · exact Or.inl (E.inv_mem hx)
    · refine Or.inr ?_
      have hsx : s₀ * (x * s₀⁻¹) * s₀⁻¹ ∈ E := hnorm s₀ hs₀ _ hx
      have e : x⁻¹ * s₀⁻¹ = (s₀ * s₀)⁻¹ * (s₀ * (x * s₀⁻¹) * s₀⁻¹)⁻¹ := by group
      rw [e, hsq, inv_one, one_mul]
      exact E.inv_mem hsx

/-- Characteristic `2`: `O = E ∪ E s_t` for any `t` with `Q t = 1`. -/
theorem af_orth_cosets_charTwo [CharP K 2] (hQ : (polarBilin Q).Nondegenerate)
    (h6 : 6 ≤ Module.finrank K V) {P₁ P₂ : HypPair Q} (h₁₂ : P₁.Orth P₂) {t : V} (ht : Q t = 1)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    ∃ r : V ≃ₗ[K] V, (r = 1 ∨ r = reflect Q t) ∧ (g : V ≃ₗ[K] V) * r⁻¹ ∈ elementaryGroup Q := by
  have hgen := orthogonalGroup_eq_closure_reflect_of_finite hQ h6
  have hnorm : ∀ g ∈ TauCeti.QuadraticMap.orthogonalGroup Q, ∀ x ∈ elementaryGroup Q,
      g * x * g⁻¹ ∈ elementaryGroup Q := fun g hg x hx => conj_mem_elementaryGroup hg hx
  have key := af_closure_cosets_two (elementaryGroup Q) (TauCeti.QuadraticMap.orthogonalGroup Q)
    hnorm _ hgen (reflect Q t) (reflect_mem_orthogonalGroup Q t) (reflect_mul_self Q t) (by
      rintro _ ⟨v, hv, rfl⟩
      right
      rw [reflect_inv]
      have ht0 : Q t ≠ 0 := by rw [ht]; exact one_ne_zero
      exact reflect_mul_reflect_mem_of_eq_sq_mul hQ h₁₂ ht0 (one_ne_zero) (by
        rw [one_pow, one_mul, ht]; exact hv))
  rcases key g g.2 with h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨reflect Q t, Or.inr rfl, by simpa using h⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
