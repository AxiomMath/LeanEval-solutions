module

public import LeanEval.Ore.Lie.ReeG2.Abstract
public import Mathlib.Data.Finite.Card

/-!
# Abstract Ellers–Gordeev assembly

For a finite group `Γ` with a subgroup `U`, a regular element `h` normalising `U`, an element `w`
inverting `h`, and a Gauss decomposition up to conjugacy outside a subgroup `B`: every element outside
`B` is a commutator (`nonB_of_gauss`), and with the Borel part also every element (`ore_of_gauss_borel`).
Shared by the Ree families.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Abstract Ellers–Gordeev assembly (shared by the Ree families): a regular element `h`
normalising `U`, inverted by `w`, a Gauss decomposition up to conjugacy outside the Borel `B`, and
the Borel part, give Ore. -/
theorem ore_of_gauss_borel {Γ : Type*} [Group Γ] [Finite Γ] (B U : Subgroup Γ) (h w : Γ)
    (hU : ∀ u ∈ U, h * u * h⁻¹ ∈ U) (hU' : ∀ u ∈ U, h⁻¹ * u * h ∈ U)
    (hfix : ∀ u ∈ U, h * u * h⁻¹ = u → u = 1) (hwh : w⁻¹ * h * w = h⁻¹)
    (gauss : ∀ g : Γ, g ∉ B → ∃ c x z : Γ, x ∈ U ∧ z ∈ U.map (MulAut.conj w).toMonoidHom ∧
      c * g * c⁻¹ = x * z)
    (borel : ∀ g ∈ B, g ∈ commutatorSet Γ) :
    commutatorSet Γ = Set.univ := by
  haveI : Finite U := inferInstance
  haveI : Finite (U.map (MulAut.conj w).toMonoidHom) := inferInstance
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hg : g ∈ B
  · exact borel g hg
  obtain ⟨c, x, z, hx, hz, hcg⟩ := gauss g hg
  have hconj : ∀ u : Γ, h * (w * u * w⁻¹) * h⁻¹ = w * (h⁻¹ * u * h) * w⁻¹ := by
    intro u
    calc h * (w * u * w⁻¹) * h⁻¹ = w * ((w⁻¹ * h * w) * u * (w⁻¹ * h * w)⁻¹) * w⁻¹ := by group
      _ = w * (h⁻¹ * u * h) * w⁻¹ := by rw [hwh]; group
  have hV : ∀ v ∈ U.map (MulAut.conj w).toMonoidHom,
      h * v * h⁻¹ ∈ U.map (MulAut.conj w).toMonoidHom := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨h⁻¹ * u * h, hU' u hu, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (hconj u).symm
  have hVfix : ∀ v ∈ U.map (MulAut.conj w).toMonoidHom, h * v * h⁻¹ = v → v = 1 := by
    rintro _ ⟨u, hu, rfl⟩ hfix'
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hfix' ⊢
    rw [hconj] at hfix'
    have h1 : h⁻¹ * u * h = u := by
      have := congrArg (fun y => w⁻¹ * y * w) hfix'
      simpa [mul_assoc] using this
    have h2 : h * u * h⁻¹ = u := by
      calc h * u * h⁻¹ = h * (h⁻¹ * u * h) * h⁻¹ := by rw [h1]
        _ = u := by group
    have := hfix u hu h2
    rw [this]; group
  have := mem_commutatorSet_of_fixedPointFree h U (U.map (MulAut.conj w).toMonoidHom)
    hU hV hfix (fun v hv hf => hVfix v hv hf) x z hx hz
  rw [← hcg] at this
  obtain ⟨p, q, hpq⟩ := this
  refine ⟨c⁻¹ * p * c, c⁻¹ * q * c, ?_⟩
  have e : g = c⁻¹ * (c * g * c⁻¹) * c := by group
  rw [e, ← hpq]; group


/-- Non-Borel part of the abstract Ellers–Gordeev assembly: a regular element `h` normalising `U`,
inverted by `w`, and a Gauss decomposition up to conjugacy outside the Borel `B`, make every `g ∉ B`
a commutator. -/
theorem nonB_of_gauss {Γ : Type*} [Group Γ] [Finite Γ] (B U : Subgroup Γ) (h w : Γ)
    (hU : ∀ u ∈ U, h * u * h⁻¹ ∈ U) (hU' : ∀ u ∈ U, h⁻¹ * u * h ∈ U)
    (hfix : ∀ u ∈ U, h * u * h⁻¹ = u → u = 1) (hwh : w⁻¹ * h * w = h⁻¹)
    (gauss : ∀ g : Γ, g ∉ B → ∃ c x z : Γ, x ∈ U ∧ z ∈ U.map (MulAut.conj w).toMonoidHom ∧
      c * g * c⁻¹ = x * z) :
    ∀ g : Γ, g ∉ B → g ∈ commutatorSet Γ := by
  haveI : Finite U := inferInstance
  haveI : Finite (U.map (MulAut.conj w).toMonoidHom) := inferInstance
  intro g hg
  obtain ⟨c, x, z, hx, hz, hcg⟩ := gauss g hg
  have hconj : ∀ u : Γ, h * (w * u * w⁻¹) * h⁻¹ = w * (h⁻¹ * u * h) * w⁻¹ := by
    intro u
    calc h * (w * u * w⁻¹) * h⁻¹ = w * ((w⁻¹ * h * w) * u * (w⁻¹ * h * w)⁻¹) * w⁻¹ := by group
      _ = w * (h⁻¹ * u * h) * w⁻¹ := by rw [hwh]; group
  have hV : ∀ v ∈ U.map (MulAut.conj w).toMonoidHom,
      h * v * h⁻¹ ∈ U.map (MulAut.conj w).toMonoidHom := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨h⁻¹ * u * h, hU' u hu, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (hconj u).symm
  have hVfix : ∀ v ∈ U.map (MulAut.conj w).toMonoidHom, h * v * h⁻¹ = v → v = 1 := by
    rintro _ ⟨u, hu, rfl⟩ hfix'
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hfix' ⊢
    rw [hconj] at hfix'
    have h1 : h⁻¹ * u * h = u := by
      have := congrArg (fun y => w⁻¹ * y * w) hfix'
      simpa [mul_assoc] using this
    have h2 : h * u * h⁻¹ = u := by
      calc h * u * h⁻¹ = h * (h⁻¹ * u * h) * h⁻¹ := by rw [h1]
        _ = u := by group
    have := hfix u hu h2
    rw [this]; group
  have := mem_commutatorSet_of_fixedPointFree h U (U.map (MulAut.conj w).toMonoidHom)
    hU hV hfix (fun v hv hf => hVfix v hv hf) x z hx hz
  rw [← hcg] at this
  obtain ⟨p, q, hpq⟩ := this
  refine ⟨c⁻¹ * p * c, c⁻¹ * q * c, ?_⟩
  have e : g = c⁻¹ * (c * g * c⁻¹) * c := by group
  rw [e, ← hpq]; group

/-- If `t` normalises the finite subgroup `U` and fixes only `1` in it, then every `z ∈ U` has
`z * t` conjugate to `t` by an element of `U`. -/
theorem exists_conj_of_fixedPointFree {Γ : Type*} [Group Γ] [Finite Γ] (U : Subgroup Γ) (t : Γ)
    (hU : ∀ u ∈ U, t * u * t⁻¹ ∈ U) (hfix : ∀ u ∈ U, t * u * t⁻¹ = u → u = 1)
    (z : Γ) (hz : z ∈ U) : ∃ v ∈ U, v * t * v⁻¹ = z * t := by
  haveI : Finite U := inferInstance
  let f : U → U := fun v =>
    ⟨(v : Γ) * t * (v : Γ)⁻¹ * t⁻¹, by
      have : (v : Γ) * (t * (v : Γ)⁻¹ * t⁻¹) ∈ U := U.mul_mem v.2 (hU _ (U.inv_mem v.2))
      simpa [mul_assoc] using this⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : (a : Γ) * t * (a : Γ)⁻¹ * t⁻¹ = (b : Γ) * t * (b : Γ)⁻¹ * t⁻¹ :=
      congrArg Subtype.val hab
    have e : (a : Γ) * t * (a : Γ)⁻¹ = (b : Γ) * t * (b : Γ)⁻¹ := mul_right_cancel hab'
    have hc : ((b : Γ)⁻¹ * (a : Γ)) * t * ((b : Γ)⁻¹ * (a : Γ))⁻¹ = t := by
      calc ((b : Γ)⁻¹ * (a : Γ)) * t * ((b : Γ)⁻¹ * (a : Γ))⁻¹
          = (b : Γ)⁻¹ * ((a : Γ) * t * (a : Γ)⁻¹) * (b : Γ) := by group
        _ = t := by rw [e]; group
    have hct : ((b : Γ)⁻¹ * (a : Γ)) * t = t * ((b : Γ)⁻¹ * (a : Γ)) :=
      (mul_inv_eq_iff_eq_mul.1 hc)
    have : t * ((b : Γ)⁻¹ * (a : Γ)) * t⁻¹ = (b : Γ)⁻¹ * (a : Γ) := by
      rw [← hct]; group
    have h1 := hfix _ (U.mul_mem (U.inv_mem b.2) a.2) this
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨z, hz⟩
  refine ⟨v, v.2, ?_⟩
  have := congrArg Subtype.val hv
  simp only [f] at this
  calc (v : Γ) * t * (v : Γ)⁻¹ = ((v : Γ) * t * (v : Γ)⁻¹ * t⁻¹) * t := by group
    _ = z * t := by rw [this]

/-- Commutators are conjugation invariant: if `g ∈ commutatorSet G` then so is `c * g * c⁻¹`. -/
theorem conj_mem_commutatorSet_of_mem {G : Type*} [Group G] {g : G} (c : G)
    (hg : g ∈ commutatorSet G) : c * g * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := hg
  exact ⟨c * a * c⁻¹, c * b * c⁻¹, by group⟩

end CFSG.LeanEval.Ore
