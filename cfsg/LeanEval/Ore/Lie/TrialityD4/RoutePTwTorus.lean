module

public import LeanEval.Ore.Lie.TrialityD4.Fields
public import CFSG.ClassicalInvolution.ModelFacts.G2D4TD4Tori
public import CFSG.ClassicalInvolution.ModelFacts.G2D4SL2Lin
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# `Levi j` realises every `diag(d,1)` conjugation on `rho j` (piece B of twisted route P)

`Realised j d`: some `x ∈ Levi j` acts on `rho j (SL₂)` as conjugation by `diag(d,1)`.  Squares come
from `tt j`; a non-square from the other simple torus (`torus_conj_slLong/Short`).
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.ClassicalInvolution CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.TitsSimplicity CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedD4
  CFSG.LieType.RootSystem CFSG.LieType.Steinberg.Adjoint CFSG.ClassicalInvolution.G2D4Models
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

open scoped MatrixGroups

section Field

theorem nonsq_mul {F : Type} [Field F] [Finite F] {a b : F} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a * b) := by
  classical
  have := Fintype.ofFinite F
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 ha, quadraticChar_neg_one_iff_not_isSquare.2 hb]
  norm_num

theorem dgl_mul {F : Type} [Field F] (d e : Fˣ) :
    G2D4Models.diagGL (d * e) = G2D4Models.diagGL d * G2D4Models.diagGL e := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [G2D4Models.diagGL]

theorem hsl_conj {F : Type} [Field F] (s : Fˣ) (C : SL2 F) :
    HSL s * C * (HSL s)⁻¹ = glConjSL (G2D4Models.diagGL (s * s)) C := by
  have := conj_eq_of_generators (Φ := MonoidHom.id (SL2 F)) (x := HSL s)
    (glConjSL (G2D4Models.diagGL (s * s))) (fun c => ?_) (fun c => ?_) C
  · simpa using this
  · rw [glConjSL_diag_uSL]
    apply SL2_ext <;> simp [coe_HSL, coe_uSL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;> field_simp
  · rw [glConjSL_diag_vSL]
    apply SL2_ext <;> simp [coe_HSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;> field_simp

theorem unit_isSquare_iff {F : Type} [Field F] (a : Fˣ) : IsSquare a ↔ IsSquare (a : F) := by
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, by simp⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h => a.ne_zero (by rw [hy, h, mul_zero])
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

theorem nonsq_mul_units {F : Type} [Field F] [Finite F] {a b : Fˣ} (ha : ¬IsSquare a)
    (hb : ¬IsSquare b) : IsSquare (a * b) := by
  rw [unit_isSquare_iff] at *
  simpa using nonsq_mul ha hb

theorem all_sq_of_char_two {F : Type} [Field F] [Finite F] (h : ringChar F = 2) (a : Fˣ) :
    IsSquare a := by
  rw [unit_isSquare_iff]; exact FiniteField.isSquare_of_char_two h _

end Field

section Realised

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- some element of `Levi j` acts on `rho j` as conjugation by `diag(d,1)` -/
@[expose] def Realised (j : Fin (Tag.rank .G2)) (d : (Apar σ j)ˣ) : Prop :=
  ∃ x ∈ Levi hσ j, ∀ C, x * rho hσ j C * x⁻¹ = rho hσ j (glConjSL (G2D4Models.diagGL d) C)

theorem Realised.mul {j : Fin (Tag.rank .G2)} {d e : (Apar σ j)ˣ} (hd : Realised hσ j d)
    (he : Realised hσ j e) : Realised hσ j (d * e) := by
  obtain ⟨x, hx, hxd⟩ := hd
  obtain ⟨y, hy, hye⟩ := he
  refine ⟨x * y, mul_mem hx hy, fun C => ?_⟩
  rw [dgl_mul, glConjSL_mul, ← hxd, ← hye]
  group

theorem realised_sq (j : Fin (Tag.rank .G2)) (s : (Apar σ j)ˣ) : Realised hσ j (s * s) :=
  ⟨tt hσ j s, tor_le_levi hσ j (tt_mem_tor hσ j s), fun C => by
    show rho hσ j (HSL s) * rho hσ j C * (rho hσ j (HSL s))⁻¹ = _
    rw [← map_inv, ← map_mul, ← map_mul, hsl_conj]⟩

theorem mem_fixed_iff (σ : K →+* K) (a : K) : a ∈ fixedField σ ↔ σ a = a :=
  RingHom.mem_eqLocusField

include hσ in
theorem nonsq_long (t0 : (fixedField σ)ˣ) (ht : ¬IsSquare t0) :
    ∃ e : (Apar σ ⟨0, by decide⟩)ˣ, ¬IsSquare e ∧ Realised hσ ⟨0, by decide⟩ e := by
  let t : Kˣ := Units.map (fixedField σ).subtype.toMonoidHom t0
  have hst : σ (t : K) = t := mem_fixed_iff σ _ |>.1 t0.1.2
  have hx := twistedIncl_slShort_HSL hσ t
  obtain ⟨s, hs, hconj⟩ := torus_conj_slLong hσ hx
  have c1 : d4.cartan (nd 0) (nd 2) = -1 := by decide
  have c2 : d4.cartan (nd 1) (nd 2) = -1 := by decide
  have c3 : d4.cartan (nd 3) (nd 2) = -1 := by decide
  have hs' : (((s : (fixedField σ)ˣ) : fixedField σ) : K) = (t : K)⁻¹ * (t : K)⁻¹ * (t : K)⁻¹ := by
    rw [hs]
    simp [c1, c2, c3, hst]
  have hs2 : s = t0⁻¹ * t0⁻¹ * t0⁻¹ := by
    apply Units.ext; apply Subtype.ext
    rw [hs']; simp [t]
  refine ⟨s, fun hsq => ht ?_, slShort σ hσ (HSL t), tor_le_levi hσ _
    (tt_mem_tor hσ ⟨1, by decide⟩ t), hconj⟩
  have : IsSquare (t0⁻¹) := by
    have h := hsq.mul (⟨t0, rfl⟩ : IsSquare (t0 * t0))
    have e : s * (t0 * t0) = t0⁻¹ := by rw [hs2]; group
    obtain ⟨u, hu⟩ := h
    exact ⟨u, e.symm.trans hu⟩
  simpa using this.inv

include hσ in
theorem sq_descend (t0 : (fixedField σ)ˣ) (u : Kˣ) (hu : ((t0 : fixedField σ) : K) = u * u) :
    IsSquare t0 := by
  have h1 : σ (t0 : K) = t0 := (mem_fixed_iff σ _).1 t0.1.2
  have h2 : (σ u - u) * (σ u + u) = 0 := by
    have : σ (u * u) = u * u := by rw [← hu]; exact h1
    rw [map_mul] at this
    linear_combination this
  have h3 : σ (u : K) = u := by
    rcases mul_eq_zero.1 h2 with h | h
    · linear_combination h
    · have h4 : σ (u : K) = -u := by linear_combination h
      have h6 : σ (σ (u : K)) = u := by rw [h4, map_neg, h4, neg_neg]
      have h5 : σ (σ (σ (u : K))) = σ u := by rw [h6]
      rw [hσ] at h5
      exact h5.symm
  have hne : (u : K) ≠ 0 := u.ne_zero
  refine ⟨Units.mk0 ⟨u, (mem_fixed_iff σ _).2 h3⟩ (fun h => hne (congrArg Subtype.val h)), ?_⟩
  apply Units.ext; apply Subtype.ext
  simpa using hu

include hσ in
theorem nonsq_short (t0 : (fixedField σ)ˣ) (ht : ¬IsSquare t0) :
    ∃ e : (Apar σ ⟨1, by decide⟩)ˣ, ¬IsSquare e ∧ Realised hσ ⟨1, by decide⟩ e := by
  have hx := twistedIncl_slLong_HSL hσ t0
  obtain ⟨s, hs, hconj⟩ := torus_conj_slShort hσ hx
  have c1 : d4.cartan (nd 2) (nd 0) = -1 := by decide
  have hs' : (s : K) = ((t0 : fixedField σ) : K)⁻¹ := by
    rw [hs]
    simp [c1]
  refine ⟨s, fun hsq => ht ?_, slLong σ hσ (HSL t0), tor_le_levi hσ _
    (tt_mem_tor hσ ⟨0, by decide⟩ t0), hconj⟩
  have h : IsSquare (s * (Units.map (fixedField σ).subtype.toMonoidHom t0 *
      Units.map (fixedField σ).subtype.toMonoidHom t0)) :=
    hsq.mul ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := h
  apply sq_descend hσ t0 u
  have e2 := congrArg (fun v : Kˣ => (v : K)) hu
  simp only [Units.val_mul, Units.coe_map] at e2
  rw [hs'] at e2
  have h0 : ((t0 : fixedField σ) : K) ≠ 0 := fun h => t0.ne_zero (Subtype.ext h)
  simp at e2
  rw [← e2]

include hσ in
/-- every `diag(d,1)` conjugation on `rho j` is realised in `Levi j` -/
theorem realised_all [Finite K] (j : Fin (Tag.rank .G2)) (d : (Apar σ j)ˣ) : Realised hσ j d := by
  have hall : (∀ d : (Apar σ j)ˣ, IsSquare d) → Realised hσ j d := fun h => by
    obtain ⟨s, hs⟩ := h d
    rw [hs]; exact realised_sq hσ j s
  have hnon : (∃ e : (Apar σ j)ˣ, ¬IsSquare e ∧ Realised hσ j e) → Realised hσ j d := by
    rintro ⟨e, he, hre⟩
    by_cases hd : IsSquare d
    · obtain ⟨s, hs⟩ := hd
      rw [hs]; exact realised_sq hσ j s
    · have hsq : IsSquare (e⁻¹ * d) :=
        nonsq_mul_units (fun h => he (by simpa using h.inv)) hd
      obtain ⟨s, hs⟩ := hsq
      have : d = e * (s * s) := by rw [← hs]; group
      rw [this]; exact Realised.mul hσ hre (realised_sq hσ j s)
  by_cases hex : ∃ t : (fixedField σ)ˣ, ¬IsSquare t
  · obtain ⟨t, ht⟩ := hex
    apply hnon
    match j with
    | ⟨0, _⟩ => exact nonsq_long hσ t ht
    | ⟨1, _⟩ => exact nonsq_short hσ t ht
  · push Not at hex
    match j with
    | ⟨0, _⟩ => exact hall hex
    | ⟨1, _⟩ =>
      apply hall
      have h2 : ringChar (fixedField σ) = 2 := by
        by_contra hne
        obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hne
        have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
        exact ha (by simpa using (unit_isSquare_iff (Units.mk0 a ha0)).1 (hex _))
      have : CharP K 2 := by
        haveI : CharP (fixedField σ) (ringChar (fixedField σ)) := ringChar.charP _
        have : CharP K (ringChar (fixedField σ)) :=
          charP_of_injective_ringHom (f := (fixedField σ).subtype) Subtype.val_injective
            (ringChar (fixedField σ))
        rwa [h2] at this
      intro a
      exact all_sq_of_char_two (ringChar.eq K 2) a

end Realised

end CFSG.LeanEval.Ore.TrialityD4Core
