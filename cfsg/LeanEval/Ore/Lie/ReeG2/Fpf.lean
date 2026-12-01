module

public import CFSG.LieType.Ree.SmallReeTorusAction
public import CFSG.LieType.Ree.SmallReeFieldPowers
public import CFSG.LieType.Ree.SmallReeCoordinateProduct
public import CFSG.LieType.Ree.FixedSubgroupData
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Fixed-point-free torus elements in the Ree group

`reeTorusΓ s` is the torus element of `²G₂` attached to `s ∈ Kˣ`. For `|K| = 3^(2a+1)`, `a ≥ 1`,
`exists_torus_fixedPointFree` provides one acting without nontrivial fixed points on the root groups.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]

/-- The torus element `smallReeTorusElt a K s`, as an element of `Γ = ²G₂(K)`. -/
@[expose] noncomputable def reeTorusΓ (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) :
    ReeTag.G2.reeGamma K a :=
  ⟨smallReeTorusElt a K s, (Subgroup.mem_inf.1 (ReeTag.smallReeTorusElt_mem hK s)).2⟩

theorem fixed_coord (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ)
    (h1 : (s ^ (2 * 3 ^ a - 1) : Kˣ) ≠ 1) (h2 : (s ^ (1 - (3 ^ a : ℤ)) : Kˣ) ≠ 1)
    (h3 : (s ^ 3 ^ a : Kˣ) ≠ 1) :
    ∀ t b c : K,
      smallReeTorusElt a K s * smallReeCoord a K t b c * (smallReeTorusElt a K s)⁻¹ =
        smallReeCoord a K t b c → t = 0 ∧ b = 0 ∧ c = 0 := by
  intro t b c hfix'
  have hbij := ReeTag.bijOn_smallReeCoord (a := a) hK
  have hc := ReeTag.smallReeTorusElt_conj_smallReeCoord hK s t b c
  have hfix'' := hc.symm.trans hfix'
  have := hbij.2.1 (Set.mem_univ ((((s ^ (2 * 3 ^ a - 1) : Kˣ) : K) * t,
    ((s ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b, (s : K) ^ 3 ^ a * c) : K × K × K))
    (Set.mem_univ ((t, b, c) : K × K × K)) hfix''
  simp only [Prod.mk.injEq] at this
  obtain ⟨e1, e2, e3⟩ := this
  have hne : ∀ {x : K} (y : K), x ≠ 1 → x * y = y → y = 0 := fun {x} y hx h => by
    by_contra hy
    exact hx (mul_right_cancel₀ hy (by simpa using h))
  exact ⟨hne t (fun h => h1 (Units.ext (by simpa using h))) e1,
    hne b (fun h => h2 (Units.ext (by simpa using h))) e2,
    hne c (fun h => h3 (Units.ext (by simpa using h))) e3⟩

/-- A torus element all of whose three root characters are nontrivial has no nontrivial fixed
points on `U`. -/
theorem torus_fpf_of (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ)
    (h1 : (s ^ (2 * 3 ^ a - 1) : Kˣ) ≠ 1) (h2 : (s ^ (1 - (3 ^ a : ℤ)) : Kˣ) ≠ 1)
    (h3 : (s ^ 3 ^ a : Kˣ) ≠ 1) :
    ∀ u : ReeTag.G2.reeGamma K a, (u : ModGL ReeTag.G2.tag K) ∈
      ReeTag.G2.reeFixedPosUnipotent K a →
      reeTorusΓ hK s * u * (reeTorusΓ hK s)⁻¹ = u → u = 1 := by
  intro u hu hfix
  have key := fixed_coord hK s h1 h2 h3
  have hbij := ReeTag.bijOn_smallReeCoord (a := a) hK
  obtain ⟨⟨t, b, c⟩, -, hu'⟩ := hbij.2.2 hu
  have hu'' : (u : ModGL ReeTag.G2.tag K) = smallReeCoord a K t b c := hu'.symm
  have hfix' := congrArg Subtype.val hfix
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hfix'
  rw [hu''] at hfix'
  have := key t b c hfix'
  obtain ⟨rfl, rfl, rfl⟩ := this
  apply Subtype.ext
  rw [hu'', smallReeCoord_zero]
  rfl


/-- A generator of `Kˣ` acts on the unipotent radical `U` of `Γ` without nontrivial fixed points. -/
theorem exists_torus_fixedPointFree (ha : 1 ≤ a) (hK : Nat.card K = 3 ^ (2 * a + 1)) :
    ∃ s : Kˣ, ∀ u : ReeTag.G2.reeGamma K a, (u : ModGL ReeTag.G2.tag K) ∈
      ReeTag.G2.reeFixedPosUnipotent K a →
      reeTorusΓ hK s * u * (reeTorusΓ hK s)⁻¹ = u → u = 1 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardU : Nat.card Kˣ = 3 ^ (2 * a + 1) - 1 := by rw [Nat.card_units, hK]
  have hord : orderOf s = 3 ^ (2 * a + 1) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hs, hcardU]
  -- numerical facts: θ = 3^a
  have hθ3 : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hq : 3 ^ (2 * a + 1) = 3 * (3 ^ a * 3 ^ a) := by ring
  have hsq : 3 * 3 ^ a ≤ 3 ^ a * 3 ^ a := Nat.mul_le_mul_right _ hθ3
  have hlt : 2 * 3 ^ a - 1 < orderOf s := by rw [hord, hq]; omega
  have hlt' : 3 ^ a < orderOf s := by rw [hord, hq]; omega
  have h1 : (s ^ (2 * 3 ^ a - 1) : Kˣ) ≠ 1 := fun h =>
    absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega)
  have h3 : (s ^ 3 ^ a : Kˣ) ≠ 1 := fun h =>
    absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega)
  have h2 : (s ^ (1 - (3 ^ a : ℤ)) : Kˣ) ≠ 1 := by
    intro h
    have hd := (orderOf_dvd_iff_zpow_eq_one).2 h
    have hd' : (orderOf s : ℤ) ∣ ((3 ^ a - 1 : ℕ) : ℤ) := by
      have := (dvd_neg).2 hd
      have e : -(1 - (3 ^ a : ℤ)) = ((3 ^ a - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ 3 ^ a)]; ring
      rwa [e] at this
    have := Int.le_of_dvd (by omega) hd'
    omega
  exact ⟨s, torus_fpf_of hK s h1 h2 h3⟩

theorem coe_reeTorusΓ (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) :
    ((reeTorusΓ hK s : ReeTag.G2.reeGamma K a) : ModGL ReeTag.G2.tag K) = smallReeTorusElt a K s :=
  rfl

theorem reeTorusΓ_inv (hK : Nat.card K = 3 ^ (2 * a + 1)) (r : Kˣ) :
    reeTorusΓ hK r⁻¹ = (reeTorusΓ hK r)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
  have e : smallReeTorusElt a K r⁻¹ * smallReeTorusElt a K r = 1 := by
    rw [← smallReeTorusElt_mul, inv_mul_cancel, smallReeTorusElt_one]
  simp only [Subgroup.coe_mul, coe_reeTorusΓ, Subgroup.coe_one]
  exact e

/-- The torus normalises `U` inside `Γ`. -/
theorem reeTorusΓ_conj_mem (hK : Nat.card K = 3 ^ (2 * a + 1)) (r : Kˣ)
    (u : ReeTag.G2.reeGamma K a) (hu : (u : ModGL ReeTag.G2.tag K) ∈
      ReeTag.G2.reeFixedPosUnipotent K a) :
    ((reeTorusΓ hK r * u * (reeTorusΓ hK r)⁻¹ : ReeTag.G2.reeGamma K a) :
      ModGL ReeTag.G2.tag K) ∈ ReeTag.G2.reeFixedPosUnipotent K a := by
  have hbij := ReeTag.bijOn_smallReeCoord (a := a) hK
  obtain ⟨⟨t, b, c⟩, -, hu'⟩ := hbij.2.2 hu
  have hu'' : (u : ModGL ReeTag.G2.tag K) = smallReeCoord a K t b c := hu'.symm
  have hc := ReeTag.smallReeTorusElt_conj_smallReeCoord hK r t b c
  have h1 := hbij.1 (Set.mem_univ ((((r ^ (2 * 3 ^ a - 1) : Kˣ) : K) * t,
    ((r ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b, (r : K) ^ 3 ^ a * c) : K × K × K))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_reeTorusΓ, hu'']
  have h1' : (smallReeCoord a K (((r ^ (2 * 3 ^ a - 1) : Kˣ) : K) * t)
    (((r ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b) ((r : K) ^ 3 ^ a * c) : ModGL ReeTag.G2.tag K) ∈
      ReeTag.G2.reeFixedPosUnipotent K a := h1
  exact Eq.subst (motive := fun x : ModGL ReeTag.G2.tag K => x ∈ ReeTag.G2.reeFixedPosUnipotent K a)
    hc.symm h1'

end CFSG.LeanEval.Ore
