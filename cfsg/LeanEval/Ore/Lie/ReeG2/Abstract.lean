module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Group

/-!
# Abstract Ellers–Gordeev step via fixed-point-freeness

If `h` normalises finite subgroups `U`, `V` and fixes only `1` in each, then `u ↦ u⁻¹ (h u h⁻¹)`
and `v ↦ h v h⁻¹ v⁻¹` are bijections (Lang-type argument, `exists_inv_mul_conj`), whence every
`x * z` with `x ∈ U`, `z ∈ V` is a commutator (`mem_commutatorSet_of_fixedPointFree`).
-/

public section

namespace CFSG.LeanEval.Ore

/-- Lang-type surjectivity: if `h` normalises the finite subgroup `U` and fixes only `1` in it,
then every `x ∈ U` is `u⁻¹ (h u h⁻¹)` for some `u ∈ U`. -/
theorem exists_inv_mul_conj {G : Type*} [Group G] (h : G) (U : Subgroup G) [Finite U]
    (hU : ∀ u ∈ U, h * u * h⁻¹ ∈ U) (hU1 : ∀ u ∈ U, h * u * h⁻¹ = u → u = 1) :
    ∀ x ∈ U, ∃ u ∈ U, u⁻¹ * (h * u * h⁻¹) = x := by
  let f : U → U := fun u => ⟨u⁻¹ * (h * u * h⁻¹), U.mul_mem (U.inv_mem u.2) (hU _ u.2)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : (a : G)⁻¹ * (h * a * h⁻¹) = (b : G)⁻¹ * (h * b * h⁻¹) := congrArg Subtype.val hab
    have e : (b : G) * (a : G)⁻¹ * (h * a * h⁻¹) = h * b * h⁻¹ := by
      have := congrArg (fun t => (b : G) * t) hab'
      rw [← mul_assoc] at this
      rw [this]; group
    have : h * ((b : G) * (a : G)⁻¹) * h⁻¹ = (b : G) * (a : G)⁻¹ := by
      have e2 : h * ((b : G) * (a : G)⁻¹) * h⁻¹ = (h * b * h⁻¹) * (h * a * h⁻¹)⁻¹ := by group
      rw [e2, ← e]; group
    have h1 := hU1 _ (U.mul_mem b.2 (U.inv_mem a.2)) this
    exact Subtype.ext (mul_inv_eq_one.1 h1).symm
  intro x hx
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨x, hx⟩
  exact ⟨u, u.2, congrArg Subtype.val hu⟩

/-- Ellers–Gordeev step: if `h` normalises the finite subgroups `U`, `V` and fixes only `1` in
each, then every product `x * z` (`x ∈ U`, `z ∈ V`) is a commutator, and so is every conjugate. -/
theorem mem_commutatorSet_of_fixedPointFree {G : Type*} [Group G] (h : G) (U V : Subgroup G)
    [Finite U] [Finite V]
    (hU : ∀ u ∈ U, h * u * h⁻¹ ∈ U) (hV : ∀ v ∈ V, h * v * h⁻¹ ∈ V)
    (hU1 : ∀ u ∈ U, h * u * h⁻¹ = u → u = 1) (hV1 : ∀ v ∈ V, h * v * h⁻¹ = v → v = 1)
    (x z : G) (hx : x ∈ U) (hz : z ∈ V) : x * z ∈ commutatorSet G := by
  -- u ↦ u⁻¹ * (h u h⁻¹) is injective on U, hence onto
  have surjU := exists_inv_mul_conj h U hU hU1
  have surjV : ∀ z ∈ V, ∃ v ∈ V, h * v * h⁻¹ * v⁻¹ = z := by
    let f : V → V := fun v => ⟨h * v * h⁻¹ * v⁻¹, V.mul_mem (hV _ v.2) (V.inv_mem v.2)⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have hab' : h * a * h⁻¹ * (a : G)⁻¹ = h * b * h⁻¹ * (b : G)⁻¹ := congrArg Subtype.val hab
      have e : h * a * h⁻¹ * (a : G)⁻¹ * b = h * b * h⁻¹ := by
        rw [hab']; group
      have : h * ((a : G)⁻¹ * (b : G)) * h⁻¹ = (a : G)⁻¹ * (b : G) := by
        have e2 : h * ((a : G)⁻¹ * (b : G)) * h⁻¹ = (h * a * h⁻¹)⁻¹ * (h * b * h⁻¹) := by group
        rw [e2, ← e]; group
      have h1 := hV1 _ (V.mul_mem (V.inv_mem a.2) b.2) this
      exact Subtype.ext (by simpa [inv_mul_eq_one] using h1)
    intro z hz
    obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨z, hz⟩
    exact ⟨v, v.2, congrArg Subtype.val hv⟩
  obtain ⟨u, hu, rfl⟩ := surjU x hx
  obtain ⟨v, hv, rfl⟩ := surjV z hz
  -- [h, u v] = u (u⁻¹ u^h)(v^h v⁻¹) u⁻¹ ; conjugate by u
  refine ⟨u⁻¹ * h * u, v * u, ?_⟩
  group

/-- Ellers–Gordeev step in the opposite-pair form: `U` and `w U w` with a fixed-point-free `h`
inverted by the involution `w`. -/
theorem mem_commutatorSet_UV {G : Type*} [Group G] (U : Subgroup G) [Finite U] (h w : G)
    (hU : ∀ u ∈ U, h * u * h⁻¹ ∈ U) (hU' : ∀ u ∈ U, h⁻¹ * u * h ∈ U)
    (hfix : ∀ u ∈ U, h * u * h⁻¹ = u → u = 1) (hwh : w * h * w = h⁻¹) (hww : w * w = 1)
    (x u' : G) (hx : x ∈ U) (hu : u' ∈ U) : x * (w * u' * w) ∈ commutatorSet G := by
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hww
  have hwh' : w⁻¹ * h * w = h⁻¹ := by rw [hwi]; exact hwh
  have hconj : ∀ u : G, h * (w * u * w⁻¹) * h⁻¹ = w * (h⁻¹ * u * h) * w⁻¹ := by
    intro u
    calc h * (w * u * w⁻¹) * h⁻¹ = w * ((w⁻¹ * h * w) * u * (w⁻¹ * h * w)⁻¹) * w⁻¹ := by group
      _ = w * (h⁻¹ * u * h) * w⁻¹ := by rw [hwh']; group
  let V : Subgroup G := U.map (MulAut.conj w).toMonoidHom
  have hV : ∀ v ∈ V, h * v * h⁻¹ ∈ V := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨h⁻¹ * u * h, hU' u hu, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (hconj u).symm
  have hVfix : ∀ v ∈ V, h * v * h⁻¹ = v → v = 1 := by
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
  haveI : Finite V := Finite.of_equiv U (U.equivMapOfInjective (MulAut.conj w).toMonoidHom (MulAut.conj w).injective)
  have hz : w * u' * w ∈ V := ⟨u', hu, by simp [MulAut.conj_apply, hwi]⟩
  exact mem_commutatorSet_of_fixedPointFree h U V hU hV hfix hVfix x _ hx hz

/-- The commutator set is closed under conjugation. -/
theorem conj_mem_cs {G : Type*} [Group G] {g : G} (hg : g ∈ commutatorSet G) (c : G) :
    c * g * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.1 hg
  exact mem_commutatorSet_iff.2 ⟨c * x * c⁻¹, c * y * c⁻¹, by simp [commutatorElement_def, mul_assoc]⟩

theorem mem_cs_of_conj {G : Type*} [Group G] {g : G} (c : G) (h : c * g * c⁻¹ ∈ commutatorSet G) :
    g ∈ commutatorSet G := by
  have := conj_mem_cs h c⁻¹
  rwa [show c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g by group] at this

end CFSG.LeanEval.Ore
