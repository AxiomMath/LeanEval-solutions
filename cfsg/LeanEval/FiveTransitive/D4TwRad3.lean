module

public import LeanEval.FiveTransitive.D4TwRad2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Twist

variable {K : Type} [Field K] (σ : K →+* K)

/-- the twist `g ↦ φ σ(g) φ⁻¹` on `GL(RootModule)`. -/
@[expose] noncomputable abbrev tw : ModGL TwistTag.D4.tag K →* ModGL TwistTag.D4.tag K := twistHom TwistTag.D4 K σ

theorem tw_three (hσ3 : ∀ c, σ (σ (σ c)) = c) (g : ModGL TwistTag.D4.tag K) :
    tw σ (tw σ (tw σ g)) = g := by
  set d := diagramMap TwistTag.D4 K with hdd
  have hd : d ^ 3 = 1 := diagramMap_pow_order TwistTag.D4 K
  have h3d : d * d * d = 1 := by rw [← pow_three']; exact hd
  have h3 : σ.comp (σ.comp σ) = RingHom.id K := RingHom.ext hσ3
  have hid : Units.map (entrywiseHom (RingHom.id K)) g = g := by
    ext1
    simp only [Units.coe_map]
    exact entrywise_id _
  set E := Units.map (entrywiseHom σ) with hE
  have e3 : E (E (E g)) = g := by
    rw [hE, units_map_entrywiseHom_comp, units_map_entrywiseHom_comp,
      show (σ.comp σ).comp σ = RingHom.id K from RingHom.ext hσ3]
    exact hid
  have hc : ∀ x, E (d * x * d⁻¹) = d * E x * d⁻¹ := by
    intro x
    rw [map_mul, map_mul, map_inv, hE, units_map_entrywiseHom_diagramMap]
  have t : ∀ x, tw σ x = d * E x * d⁻¹ := fun x => rfl
  simp only [t, hc, e3]
  calc d * (d * (d * g * d⁻¹) * d⁻¹) * d⁻¹ = (d * d * d) * g * (d * d * d)⁻¹ := by group
    _ = g := by rw [h3d]; simp

/-- the graph automorphism on root vectors. -/
@[expose] def rhoV (γ : Vec) : Vec := permLattice TwistTag.D4.perm γ

theorem rad_rho : ∀ i, rhoV (rad i) = rad (rho i) := by
  intro i
  revert i
  decide +kernel

theorem rho_rho_rho : ∀ i, rho (rho (rho i)) = i := by decide

theorem rho_par : ∀ i, rho (par i) = par (rho i) := by decide

open Classical in
/-- the sign with which the graph automorphism conjugates `pinnedX γ`. -/
@[expose] noncomputable def eps (K : Type) [Field K] (γ : Vec) : K :=
  if h : IsRoot TwistTag.D4.tag γ then
    (diagramMap_conj_pinnedX (K := K) TwistTag.D4 h).choose else 1

theorem eps_spec (K : Type) [Field K] {γ : Vec} (h : IsRoot TwistTag.D4.tag γ) :
    eps K γ * eps K γ = 1 ∧ ∀ c : K, diagramMap TwistTag.D4 K * pinnedX TwistTag.D4.tag K γ c *
      (diagramMap TwistTag.D4 K)⁻¹ = pinnedX TwistTag.D4.tag K (rhoV γ) (eps K γ * c) := by
  classical
  have := (diagramMap_conj_pinnedX (K := K) TwistTag.D4 h).choose_spec
  unfold eps
  rw [dif_pos h]
  exact this

variable {K : Type} [Field K] (σ : K →+* K)

theorem eps_sq {γ : Vec} (h : IsRoot TwistTag.D4.tag γ) : eps K γ = 1 ∨ eps K γ = -1 :=
  mul_self_eq_one_iff.1 (eps_spec K h).1

theorem sigma_eps {γ : Vec} (h : IsRoot TwistTag.D4.tag γ) : σ (eps K γ) = eps K γ := by
  rcases eps_sq (K := K) h with e | e <;> rw [e] <;> simp

theorem tw_X {γ : Vec} (h : IsRoot TwistTag.D4.tag γ) (c : K) :
    tw σ (pinnedX TwistTag.D4.tag K γ c) =
      pinnedX TwistTag.D4.tag K (rhoV γ) (eps K γ * σ c) := by
  have e : Units.map (entrywiseHom σ) (pinnedX TwistTag.D4.tag K γ c) =
      pinnedX TwistTag.D4.tag K γ (σ c) := Units.ext (entrywise_pinnedX σ γ c)
  rw [twistHom_apply, e]
  exact (eps_spec K h).2 (σ c)

end Twist

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
